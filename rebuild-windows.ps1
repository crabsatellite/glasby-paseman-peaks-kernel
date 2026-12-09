[CmdletBinding()]
param(
    [Parameter(Mandatory)][ValidateSet('glasby','stieltjes')][string]$Paper,
    [ValidateRange(1,4)][int]$Jobs = 2,
    [string[]]$Target = @(),
    [string]$ToolchainRoot = (Join-Path $HOME '.elan\toolchains\leanprover--lean4---v4.30.0'),
    [string]$CacheRoot = (Join-Path $PSScriptRoot '.native-replay'),
    [string]$ReceiptPath,
    [switch]$Fresh,
    [switch]$KernelReplay,
    [switch]$UseExistingDependenciesOnly
)
$ErrorActionPreference = 'Stop'
if (-not $IsWindows) { throw 'Use native Windows PowerShell (pwsh), not WSL.' }
$ToolchainRoot = (Resolve-Path -LiteralPath $ToolchainRoot).Path
$lean = Join-Path $ToolchainRoot 'bin\lean.exe'
$lake = Join-Path $ToolchainRoot 'bin\lake.exe'
if (!(Test-Path -LiteralPath $lean) -or !(Test-Path -LiteralPath $lake)) { throw 'Lean 4.30.0 Windows toolchain is missing.' }
$version = (& $lean --version)
if ($LASTEXITCODE -ne 0 -or $version -notmatch 'd024af099ca4bf2c86f649261ebf59565dc8c622' -or $version -notmatch 'windows|mingw') {
    throw "Unexpected native Lean version: $version"
}
$bootstrap = Join-Path $PSScriptRoot 'bootstrap'
$packages = Join-Path $bootstrap '.lake\packages'
$manifestPath = Join-Path $bootstrap 'lake-manifest.json'
$manifestHash = (Get-FileHash -Algorithm SHA256 -LiteralPath $manifestPath).Hash
$hostMarker = Join-Path $bootstrap '.lake\windows-native-host.txt'
$markerValue = "windows|$env:PROCESSOR_ARCHITECTURE|$version|$manifestHash"
$existingLake = Test-Path -LiteralPath (Join-Path $bootstrap '.lake')
if (Test-Path -LiteralPath $hostMarker) {
    if ((Get-Content -Raw -LiteralPath $hostMarker).Trim() -ne $markerValue) {
        throw 'The existing Lake dependency tree is bound to another host/toolchain/manifest. Start with an extracted source-only copy.'
    }
} elseif ($existingLake) {
    throw 'Do not reuse an unidentified .lake tree. Start with a source-only copy; the normal Mathlib download cache remains reusable.'
} elseif (!$UseExistingDependenciesOnly) {
    New-Item -Path (Split-Path -Parent $hostMarker) -ItemType Directory -Force | Out-Null
    Set-Content -LiteralPath $hostMarker -Encoding utf8 -Value $markerValue
}
if (!$env:MATHLIB_CACHE_DIR -and (Test-Path -LiteralPath (Join-Path $HOME '.cache\mathlib'))) {
    $env:MATHLIB_CACHE_DIR = Join-Path $HOME '.cache\mathlib'
}
if (!$UseExistingDependenciesOnly) {
    Push-Location -LiteralPath $bootstrap
    try {
        & $lake env $lean --version
        if ($LASTEXITCODE -ne 0) { throw 'Lake could not restore the pinned dependencies.' }
        $subtree = if ($Paper -eq 'glasby') { Join-Path $PSScriptRoot 'work' } else {
            Join-Path $PSScriptRoot 'truncated-stieltjes-peaks\lean4\TruncatedStieltjesPeaks'
        }
        $imports = @(Get-ChildItem -LiteralPath $subtree -File -Filter '*.lean' |
            Select-String -Pattern '^(?:public )?import\s+(Mathlib(?:\.[A-Za-z0-9_]+)*)\s*$' |
            ForEach-Object { $_.Matches[0].Groups[1].Value } | Sort-Object -Unique)
        for ($i=0; $i -lt $imports.Count; $i+=35) {
            $last = [Math]::Min($i+34,$imports.Count-1)
            $chunk = @($imports[$i..$last])
            & $lake exe cache get @chunk
            if ($LASTEXITCODE -ne 0) { throw 'Mathlib cache materialization failed.' }
        }
    } finally { Pop-Location }
}
if ((Get-FileHash -Algorithm SHA256 -LiteralPath $manifestPath).Hash -ne $manifestHash) {
    throw 'Lake manifest changed; do not attest these results.'
}
$argsForReplay = @($Paper) + $Target + @('--toolchain', $ToolchainRoot, '--packages', $packages, '--cache', $CacheRoot, '--jobs', $Jobs)
if (!$ReceiptPath) {
    $label = if ($Target.Count) { 'focused' } else { 'full' }
    $ReceiptPath = Join-Path $CacheRoot "$Paper-$label-windows-build-observation.json"
}
$argsForReplay += @('--receipt', $ReceiptPath)
if ($Fresh) { $argsForReplay += '--fresh' }
if ($KernelReplay) { $argsForReplay += '--kernel-replay' }
& python -B (Join-Path $PSScriptRoot 'rebuild-native-cache.py') @argsForReplay
if ($LASTEXITCODE -ne 0) { throw "Lean replay failed for $Paper." }

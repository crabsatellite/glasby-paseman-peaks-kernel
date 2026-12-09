[CmdletBinding()]
param(
    [Parameter(Mandatory)][ValidateSet('glasby','stieltjes')][string]$Paper,
    [Parameter(Mandatory)][string]$ToolchainRoot,
    [string]$MathlibCacheDir,
    [string]$OutputCache,
    [ValidateRange(1,4)][int]$Jobs = 2,
    [switch]$UseExistingDependenciesOnly
)
$ErrorActionPreference = 'Stop'
if (-not $IsWindows) { throw 'This replay requires native Windows PowerShell, not WSL.' }
$root = Split-Path -Parent $PSScriptRoot
& python -B (Join-Path $PSScriptRoot "verify-source-bytes.py") --root $root --manifest (Join-Path $PSScriptRoot "SOURCE-BYTES.json")
if ($LASTEXITCODE -ne 0) { throw "Raw source-byte preflight failed. Use a clean extracted source copy." }
if (!$OutputCache) { $OutputCache = Join-Path $root '.native-source-comparison' }
$expected = if ($Paper -eq 'glasby') { 96 } else { 191 }
$targets = @(Get-Content (Join-Path $PSScriptRoot "$Paper-modules.txt") | Where-Object { $_ })
if ($targets.Count -ne $expected -or (@($targets | Sort-Object -Unique)).Count -ne $expected) {
    throw 'Invalid exact project-module inventory.'
}
$priorCache = $env:MATHLIB_CACHE_DIR
try {
    if ($MathlibCacheDir) { $env:MATHLIB_CACHE_DIR = (Resolve-Path -LiteralPath $MathlibCacheDir).ProviderPath }
    $receipt = Join-Path $OutputCache "$Paper-source-comparison-windows.json"
    $replayArgs = @{
      Paper = $Paper; ToolchainRoot = $ToolchainRoot; CacheRoot = $OutputCache
      Target = $targets; Jobs = $Jobs; Fresh = $true; KernelReplay = $true; ReceiptPath = $receipt
      UseExistingDependenciesOnly = $UseExistingDependenciesOnly
    }
    & (Join-Path $root 'rebuild-windows.ps1') @replayArgs
    if (!(Test-Path -LiteralPath $receipt)) { throw 'No native comparison observation was written.' }
    $r = Get-Content -Raw -LiteralPath $receipt | ConvertFrom-Json -AsHashtable
    if ($r["checker"]["status"] -ne 'passed' -or $r["modules"].Count -ne $expected -or
          @(Compare-Object ($targets | Sort-Object) ($r["modules"].Keys | Sort-Object)).Count -ne 0) {
        throw 'Native comparison observation has an incorrect scope or kernel result.'
    }
    if ($r["host"]["os"] -ne 'Windows' -or $r["fresh_project_modules"] -ne $true) {
        throw 'Observation was not from a fresh native Windows build.'
    }
    $artifacts = Join-Path (Join-Path $OutputCache 'windows-native') $Paper
    & python -B (Join-Path $PSScriptRoot 'validate-observation.py') $Paper $receipt --object-dir $artifacts
    if ($LASTEXITCODE -ne 0) { throw 'Comparison observation validation failed.' }
} finally { $env:MATHLIB_CACHE_DIR = $priorCache }

[CmdletBinding()]
param(
  [Parameter(Mandatory)][string]$LeanRoot,
  [string]$MathlibCacheDir,
  [ValidateRange(1,4)][int]$Jobs=2,
  [switch]$UseExistingDependenciesOnly
)
$ErrorActionPreference='Stop'
$argsForReplay=@{Paper='glasby';ToolchainRoot=$LeanRoot;MathlibCacheDir=$MathlibCacheDir;
  Jobs=$Jobs;UseExistingDependenciesOnly=$UseExistingDependenciesOnly}
& (Join-Path $PSScriptRoot 'comparison/Replay-Peaks-Windows.ps1') @argsForReplay

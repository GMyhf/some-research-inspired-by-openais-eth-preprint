param(
    [Parameter(Mandatory = $true)][string]$LogDirectory
)

$ErrorActionPreference = 'Stop'
$outputDirectory = [IO.Directory]::CreateDirectory($LogDirectory).FullName
$runDirectory = Join-Path $outputDirectory (Get-Date -Format 'yyyyMMdd-HHmmss-ffff')
[IO.Directory]::CreateDirectory($runDirectory) | Out-Null
Push-Location $PSScriptRoot
try {
    function Invoke-RecordedLake([string]$Name, [string[]]$Arguments) {
        & lake @Arguments 2>&1 | Tee-Object -FilePath (Join-Path $runDirectory $Name)
        if ($LASTEXITCODE -ne 0) { throw "lake $($Arguments -join ' ') failed with exit code $LASTEXITCODE" }
    }

    $sectionSources = @(Get-ChildItem -LiteralPath . -Filter 'Paper1*.lean' -File | Sort-Object Name)
    $baselineSources = @(Get-Item -LiteralPath BooleanCube.lean)
    $baselineSources += @(Get-ChildItem -LiteralPath BooleanCube -Filter '*.lean' -File -Recurse)
    $proofSources = $baselineSources + $sectionSources + @(Get-Item -LiteralPath Audit.lean)
    $modules = @($baselineSources | ForEach-Object {
        $relative = [IO.Path]::GetRelativePath($PSScriptRoot, $_.FullName)
        $relative.Substring(0, $relative.Length - $_.Extension.Length).Replace('\', '.').Replace('/', '.')
    }) + @($sectionSources | ForEach-Object { $_.BaseName })
    $modules = @($modules | Sort-Object -CaseSensitive)
    $allowedAxioms = @('propext', 'Classical.choice', 'Quot.sound')
    $holes = @($proofSources | Select-String -Pattern '\b(sorry|sorryAx|admit|axiom|native_decide|implemented_by|unsafe)\b')
    if ($holes.Count) { throw "Proof placeholder or trust override found at $($holes[0].Path):$($holes[0].LineNumber)" }

    Invoke-RecordedLake 'toolchain.log' @('env', 'lean', '--version')
    $version = (Get-Content -LiteralPath lean-toolchain -Raw).Trim().Split(':')[-1].TrimStart('v')
    if ((Get-Content -LiteralPath (Join-Path $runDirectory 'toolchain.log') -Raw) -notmatch "version $([regex]::Escape($version)),") {
        throw "Expected the pinned Lean version $version"
    }

    $manifest = Get-Content -LiteralPath lake-manifest.json -Raw | ConvertFrom-Json
    $pins = foreach ($package in $manifest.packages) {
        $checkout = Join-Path $manifest.packagesDir $package.name
        $revision = & git -C $checkout rev-parse HEAD
        if ($LASTEXITCODE -ne 0 -or $revision -cne $package.rev) {
            throw "Unexpected revision for dependency $($package.name)"
        }
        $changes = & git -C $checkout status --porcelain --untracked-files=no
        if ($LASTEXITCODE -ne 0 -or $changes) {
            throw "Unable to verify clean tracked sources for dependency $($package.name)"
        }
        "{0}  {1}" -f $revision, $package.name
    }
    $pins | Set-Content -LiteralPath (Join-Path $runDirectory 'dependency-pins.txt') -Encoding utf8NoBOM

    Invoke-RecordedLake 'build.log' @('build')

    # Use the module-local lists as the source of truth for the section checks.
    $baselineChecks = @(Select-String -LiteralPath Audit.lean -Pattern '^#print axioms (\S+)\s*$')
    $sectionChecks = foreach ($source in $sectionSources) {
        $checks = @(Select-String -LiteralPath $source.FullName -Pattern '^#print axioms (\S+)\s*$')
        if (!$checks.Count) { throw "No named axiom checks in $($source.Name)" }
        $checks
    }
    $auditFile = Join-Path $runDirectory 'NamedAudit.lean'
    @('import BooleanCube') + @($sectionSources | ForEach-Object { "import $($_.BaseName)" }) +
        @('') + @(($baselineChecks + $sectionChecks).Line) |
        Set-Content -LiteralPath $auditFile -Encoding utf8NoBOM

    Invoke-RecordedLake 'axioms.log' @('env', 'lean', '-DwarningAsError=true', $auditFile)
    $axioms = Get-Content -LiteralPath (Join-Path $runDirectory 'axioms.log') -Raw
    $outputs = [regex]::Matches($axioms, "'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
    $named = @($baselineChecks + $sectionChecks | ForEach-Object { $_.Matches[0].Groups[1].Value })
    $reported = @($outputs | ForEach-Object { $_.Groups[1].Value })
    if ($reported.Count -ne $named.Count -or (Compare-Object $named $reported -CaseSensitive)) {
        throw 'Axiom reports do not match the requested declaration names'
    }
    foreach ($row in $outputs) {
        foreach ($dependency in ($row.Groups[2].Value -split ',\s*')) {
            if ($dependency.Trim() -and $dependency.Trim() -cnotin $allowedAxioms) {
                throw "Unexpected axiom $dependency in $($row.Groups[1].Value)"
            }
        }
    }

    $theoremAuditFile = Join-Path $runDirectory 'TheoremAudit.lean'
    $theoremAudit = @'

open Lean Elab Command

run_cmd
  let env ← getEnv
  let modules : Array String := #[AUDIT_MODULES]
  let allowed : Array String := #[ALLOWED_AXIOMS]
  for name in modules do
    unless env.header.moduleNames.any (·.toString == name) do
      throwError "Missing library module {name}"
  let mut theorems : Array (Name × String) := #[]
  for (name, info) in env.constants.toList do
    if (info matches .thmInfo _) && !name.isInternal then
      if let some index := env.getModuleIdxFor? name then
        let owner := env.header.moduleNames[index.toNat]!.toString
        if modules.contains owner then
          theorems := theorems.push (name, owner)
  if theorems.isEmpty then
    throwError "No public library theorems found"
  let sortedTheorems := theorems.qsort (fun left right => Name.lt left.1 right.1)
  liftIO <| IO.println "module\tdeclaration\taxioms"
  for (name, owner) in sortedTheorems do
    let axioms ← collectAxioms name
    let names := (axioms.qsort Name.lt).map Name.toString
    liftIO <| IO.println s!"{owner}\t{name}\t{String.intercalate "," names.toList}"
    for ax in names do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
  liftIO <| IO.println s!"THEOREM_AXIOM_AUDIT {modules.size} {theorems.size}"
'@
    $moduleList = ($modules | ForEach-Object { '"' + $_ + '"' }) -join ', '
    $axiomList = ($allowedAxioms | ForEach-Object { '"' + $_ + '"' }) -join ', '
    @('import Lean.Util.CollectAxioms') + @($modules | ForEach-Object { "import $_" }) +
        @($theoremAudit.Replace('AUDIT_MODULES', $moduleList).Replace('ALLOWED_AXIOMS', $axiomList)) |
        Set-Content -LiteralPath $theoremAuditFile -Encoding utf8NoBOM

    Invoke-RecordedLake 'theorem-axioms.log' @('env', 'lean', '-DwarningAsError=true', $theoremAuditFile)
    $theoremReport = Get-Content -LiteralPath (Join-Path $runDirectory 'theorem-axioms.log') -Raw
    $summary = [regex]::Match($theoremReport, '(?m)^THEOREM_AXIOM_AUDIT (\d+) (\d+)\r?$')
    if (!$summary.Success -or [int]$summary.Groups[1].Value -ne $modules.Count) {
        throw 'Incomplete library theorem audit'
    }

    $inputs = $proofSources + @(Get-Item -LiteralPath lakefile.toml,lake-manifest.json,lean-toolchain,verify.ps1)
    $inputs | Sort-Object FullName | Get-FileHash -Algorithm SHA256 | ForEach-Object {
        $relative = [IO.Path]::GetRelativePath($PSScriptRoot, $_.Path).Replace('\', '/')
        '{0}  {1}' -f $_.Hash.ToLowerInvariant(), $relative
    } | Set-Content -LiteralPath (Join-Path $runDirectory 'source-sha256.txt') -Encoding utf8NoBOM

    $result = @(
        "Verified $($outputs.Count) axiom reports ($($baselineChecks.Count) baseline, $($sectionChecks.Count) section-specific)."
        "Audited $($summary.Groups[2].Value) public theorem declarations across $($modules.Count) library modules."
    )
    $result | Set-Content -LiteralPath (Join-Path $runDirectory 'result.txt') -Encoding utf8NoBOM
    $result
    "Logs: $runDirectory"
}
finally { Pop-Location }

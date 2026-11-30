param(
 [Parameter(Mandatory)][string]$OuterSeal,
 [Parameter(Mandatory)][string]$HighSeal,
 [Parameter(Mandatory)][string]$AdapterSeal,
 [Parameter(Mandatory)][string]$FinalSeal,
 [string]$Run='fresh-01', [switch]$ValidatedPrefix
)
$ErrorActionPreference='Stop'
[Console]::OutputEncoding=[Text.UTF8Encoding]::new()
$root=(Resolve-Path "$PSScriptRoot/../..").Path
$OuterSeal=(Resolve-Path -LiteralPath $OuterSeal).Path
$HighSeal=(Resolve-Path -LiteralPath $HighSeal).Path
$AdapterSeal=(Resolve-Path -LiteralPath $AdapterSeal).Path
$FinalSeal=(Resolve-Path -LiteralPath $FinalSeal).Path
$prefixPinned=@{
 'T2OuterDispatchSolvedEnvelope'='F3DBE56125127226EC417EC2968BBBD90F589EC08BDCA8253FB9006431CD5BF7'
 'T2RightHighKernelSharp'='8F1F9F29F6556EFA9035CA4AD20BED68BD06A6DC0D261239211550E8ED333680'
}
if($Run -notmatch '^fresh-[0-9]+$' -or (Test-Path -LiteralPath (Join-Path $PSScriptRoot $Run))){throw 'Fresh workspace only'}
$out=(New-Item -ItemType Directory (Join-Path $PSScriptRoot $Run)).FullName
$source=(New-Item -ItemType Directory (Join-Path $out 'source')).FullName
$lib=(New-Item -ItemType Directory (Join-Path $out 'objects')).FullName
$exe='E:/Lean/eth-bundle-4.24/lean-4.24.0-windows/bin/lean.exe'
function fileDigest([string]$p){(Get-FileHash -LiteralPath $p).Hash}
if((fileDigest $exe) -ne '20BC808248E38CF072F84F4EB389F8F98E5925D703BCBFA400D9DD44F310C4DB'){throw 'Lean executable pin drift'}
$config=[ordered]@{
  'T2OuterDispatchSolvedEnvelope'=@($OuterSeal,6,"$root/outer/T2OuterDispatchSolvedEnvelope.lean")
  'T2RightHighKernelSharp'=@($HighSeal,2,"$root/general/pending-native/T2RightHighKernelSharp.lean")
  'T2DenseSyntaxTannerAdapter'=@($AdapterSeal,2,"$root/verification/general-sender-bridge/T2DenseSyntaxTannerAdapter.lean")
  'T2FullyNativeBoth'=@($FinalSeal,3,"$root/general/pending-native/T2FullyNativeBoth.lean")
}
$exclude='^('+(($config.Keys|% {[regex]::Escape($_)}) -join '|')+')\.(?:olean(?:\..*)?|ilean|ir)$'
$filters=@{}
$report=[Collections.Generic.List[object]]::new()
foreach($m in $config.Keys){
 $d,$expected,$fallback=$config[$m]
 $dir=(Resolve-Path -LiteralPath $d).Path
 if(!$dir.StartsWith($root+'\',[StringComparison]::OrdinalIgnoreCase)){throw 'Seal outside project'}
 $meta=Join-Path $dir 'receipt.json'
 $rec=Get-Content -LiteralPath $meta -Raw -Encoding utf8|ConvertFrom-Json
 if($rec.status -notin @('strict-pass','strict_pass','strict pass','pass') -and !$rec.passed){throw "seal not strict $m"}
 $src1=Join-Path $dir "$m.lean"
 if(!(Test-Path -LiteralPath $src1)){$src1=$fallback}
 $origLog=Join-Path $dir "$m.log"
 if(!(Test-Path -LiteralPath $origLog)){$origLog=Join-Path $dir 'compile.log'}
 $origObj=Join-Path $dir "$m.olean"
 $sourceHash=fileDigest $src1
 $objectHash=fileDigest $origObj
 $logHash=fileDigest $origLog
 $text=(Get-Content $meta -Raw -Encoding utf8).ToUpperInvariant()
 foreach($sum in $sourceHash,$objectHash,$logHash){if(!$text.Contains($sum)){throw "Receipt does not pin this content $sum for $m"}}
 $copied=Join-Path $source "$m.lean"
 Copy-Item -LiteralPath $src1 -Destination $copied
 if((fileDigest $copied) -ne $sourceHash){throw 'copied source hash drift'}
 $log=Join-Path $out "$m.log";$obj=Join-Path $lib "$m.olean"
 $prefixUsed=$ValidatedPrefix -and $prefixPinned.ContainsKey($m)
 if($prefixUsed){
  $prior=Join-Path $PSScriptRoot 'fresh-03'
  if((fileDigest "$prior/source/$m.lean") -ne $sourceHash -or
     (fileDigest "$prior/objects/$m.olean") -ne $prefixPinned[$m] -or
     (fileDigest "$prior/$m.log") -ne $logHash){throw "Validated rebuild has drifted $m"}
  Copy-Item -LiteralPath "$prior/objects/$m.olean" -Destination $obj
  foreach($suffix in '.log','.direct-deps.txt','.lean-path-uncoalesced.txt','.lean-path.txt','.loader-hash-copy.json'){
    $from="$prior/$m$suffix"
    if(Test-Path -LiteralPath $from){Copy-Item -LiteralPath $from -Destination $out}
  }
  $ec=0
 }else{
 $loader=Join-Path $dir 'lean-path.txt'
 $paths=[Collections.Generic.List[string]]::new()
 $paths.Add($lib)
 foreach($r in ((Get-Content -LiteralPath $loader -Raw)-split ';')){
   if(!$r -or !(Test-Path -LiteralPath $r -PathType Container)){continue}
   $r=(Resolve-Path -LiteralPath $r).Path
   $hit=@(Get-ChildItem -LiteralPath $r -File | Where-Object Name -match $exclude)
   if(!$hit.Count){if(!$paths.Contains($r)){$paths.Add($r)};continue}
   if(!$r.StartsWith($root+'\',[StringComparison]::OrdinalIgnoreCase) -or @(Get-ChildItem -LiteralPath $r -Directory).Count){throw "Old target in non-flat root $r"}
   if(!$filters.ContainsKey($r)){
     $filtered=(New-Item -ItemType Directory (Join-Path $out ("filter-"+$filters.Count))).FullName
     $filters[$r]=$filtered
     foreach($f in (Get-ChildItem -LiteralPath $r -File|? {$_.Name -match '\.(?:olean(?:\..*)?|ilean|ir)$' -and $_.Name -notmatch $exclude})){
       $fd=Join-Path $filtered $f.Name
       Copy-Item -LiteralPath $f.FullName -Destination $fd
       if((fileDigest $fd) -ne (fileDigest $f.FullName)){throw 'Loader bytes changed'}
     }
   }
   if(!$paths.Contains($filters[$r])){$paths.Add($filters[$r])}
 }
 $env:LEAN_PATH=$paths -join ';'
 $recorded=Join-Path $out "$m.lean-path-uncoalesced.txt"
 [IO.File]::WriteAllText($recorded,$env:LEAN_PATH)
 if($paths.Count -gt 70){
   $tag='lean-cache-coalesce-'+[DateTime]::UtcNow.Ticks
   Push-Location
   try { & "$root/general/prepare-lean-exact-local-cache.ps1" $recorded $tag }
   finally { Pop-Location }
   $cache=Join-Path "$root/general" $tag
   $env:LEAN_PATH=Get-Content -LiteralPath "$cache/lean-path.txt" -Raw
   Copy-Item -LiteralPath "$cache/verified-copies.json" -Destination (Join-Path $out "$m.loader-hash-copy.json")
 }
 [IO.File]::WriteAllText((Join-Path $out "$m.lean-path.txt"),$env:LEAN_PATH)
 & $exe --deps $copied > (Join-Path $out "$m.direct-deps.txt")
 if($LASTEXITCODE -ne 0){throw "Dependency preflight failed for $m"}
 $log=Join-Path $out "$m.log";$obj=Join-Path $lib "$m.olean"
 & $exe "--root=$source" -j1 -DwarningAsError=true -o $obj $copied *> $log
 $ec=$LASTEXITCODE
 }
 $raw=Get-Content -LiteralPath $log -Raw -Encoding utf8
 if($ec -ne 0 -or $raw -match 'sorryAx|(?:error|warning):'){Get-Content $log -Encoding utf8;throw "Fresh compile failed $m"}
 $aud=@([regex]::Matches($raw,"(?m)^'([^'\r\n]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"))
 if($aud.Count -ne $expected){throw "Audit count $($aud.Count) expected $expected for $m"}
 foreach($a in $aud){if(!$a.Groups[2].Success){continue};foreach($ax in ($a.Groups[2].Value -split ',\s*')){
  if($ax -notin @('propext','Classical.choice','Quot.sound')){throw "Unexpected axiom $ax"}
 }}
 if((fileDigest $log) -ne $logHash){throw "Raw audit log changed from accepted object for $m"}
 if($m -eq 'T2FullyNativeBoth' -and $raw -notmatch "'SharpETH\.Ordinary\.t2_fully_native_both'"){throw 'Missing final canonical endpoint audit'}
 $report.Add(@{module=$m;source_sha256=$sourceHash;fresh_object_sha256=(fileDigest $obj);accepted_object_sha256=$objectHash;log_sha256=$logHash;accepted_receipt=(fileDigest $meta);named_audits=$aud.Count;prior_fresh_run= $(if($prefixUsed){'fresh-03'}else{$null})})
 Get-Content -LiteralPath $log -Encoding utf8
}
@{status='strict-pass';scope='Independent fresh rebuild of the final authored canonical merge targets in topological order; locks previously verified prerequisite modules, not a rebuild of official upstream or inherited proof closure';lean=(& $exe --version);modules=@($report);filtered_paths=$filters}|ConvertTo-Json -Depth 6|Set-Content (Join-Path $out 'receipt.json') -Encoding utf8
fileDigest (Join-Path $out 'receipt.json')

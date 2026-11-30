param([Parameter(Mandatory)][string]$PathFile,[Parameter(Mandatory)][string]$Output)
$ErrorActionPreference='Stop'
Set-Location $PSScriptRoot
$root=(Resolve-Path '..').Path
if($Output -notmatch '^lean-cache-coalesce-[0-9]+$' -or (Test-Path $Output)){
  throw 'Output must be a fresh workspace staging directory.'
}
$out=(New-Item -ItemType Directory $Output).FullName
$in=Get-Content -Raw -LiteralPath $PathFile
$roots=@($in.Split(';') | Where-Object {$_})
$parts=[Collections.Generic.List[object]]::new()
$queue=[Collections.Generic.List[string]]::new()
$entries=[Collections.Generic.List[object]]::new()
$stats=[ordered]@{before=$roots.Count;input=(Get-FileHash -LiteralPath $PathFile).Hash;segments=0;modules=0;overridden=0}
function flush(){
 if($queue.Count -eq 0){return}
 if($queue.Count -eq 1){$parts.Add($queue[0]);$queue.Clear();return}
 $seg=Join-Path $out "segment-$($stats.segments)"
 New-Item -ItemType Directory $seg | Out-Null
 $seen=@{}
 foreach($r in $queue){
  foreach($f in (Get-ChildItem -LiteralPath $r -Filter '*.olean' -File)){
   if($seen.ContainsKey($f.Name)){$stats.overridden++;continue}
   $seen[$f.Name]=$true
   $dest=Join-Path $seg $f.Name
   Copy-Item -LiteralPath $f.FullName -Destination $dest
   $sha=(Get-FileHash -LiteralPath $f.FullName).Hash
   if((Get-FileHash -LiteralPath $dest).Hash -ne $sha){throw "Copied olean mismatch at $dest"}
   $entries.Add([ordered]@{module=$f.BaseName;source=$f.FullName;target=$dest;sha256=$sha})
   foreach($comp in (Get-ChildItem -LiteralPath $r -File | Where-Object { $_.Name -ne $f.Name -and
       ($_.Name.StartsWith($f.Name+'.') -or $_.Name -eq ($f.BaseName+'.ilean') -or $_.Name -eq ($f.BaseName+'.ir'))})){
     Copy-Item -LiteralPath $comp.FullName -Destination (Join-Path $seg $comp.Name)
   }
   $stats.modules++
  }
 }
 $parts.Add($seg)
 $stats.segments++
 $queue.Clear()
}
foreach($x in $roots){
 if(!(Test-Path -LiteralPath $x -PathType Container)){flush;$parts.Add($x);continue}
 $r=(Resolve-Path -LiteralPath $x).Path
 if(!$r.StartsWith($root+'\',[StringComparison]::OrdinalIgnoreCase)){
   flush;$parts.Add($x);continue
 }
 $ns=@(Get-ChildItem -LiteralPath $r -Directory -Force)
 if($ns.Count -ne 0){flush;$parts.Add($x);continue}
 $queue.Add($r)
}
flush
$stats.after=$parts.Count
$stats.manifest=@($entries)
[IO.File]::WriteAllText((Join-Path $out 'lean-path.txt'),($parts -join ';'))
$stats|ConvertTo-Json -Depth 6|Set-Content -LiteralPath (Join-Path $out 'verified-copies.json') -Encoding utf8
$stats|Select-Object before,after,segments,modules,overridden|Format-List

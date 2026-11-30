import Paper7.NativeDfsActiveTaylor
import Paper7.NativeDfsDerivativeStream
import Paper7.NativeDfsOriginTableOrder
/-! From the actual probe replies for one selected point, run the
original Lagrange machine and materialize the exact nested Hermite
row records, in derivative order, at their original nominal width. -/
noncomputable section
namespace Paper7.NativeDfsActive
open NativeDfsControl NativeDfsControl.Files NativeDfsLagrange NativeDfsLagrange.Original
open NativeDfsSchedule NativeDfsOrigin.Table PermissionModulusSchedule PermissionCoordinateInput
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter

def Sampled.parent (v:Sampled):NativeDfsOrigin.Table.Parent:=
  ⟨v.z.parent.site.E,v.z.parent.site.a,v.z.parent.u,v.z.parent.p,v.ell*degree v.s,v.positive⟩
def Sampled.coords (v:Sampled) (j k:ℕ):FinitePrecision.Word v.w:=v.block j (k/degree v.s) (k%degree v.s)
def Sampled.entry (v:Sampled) (j:Fin v.d):Entry v.parent:=⟨⟨v.z.point,j⟩,v.coords j.val⟩
def Sampled.values (v:Sampled):Fin 11→ℕ:=
  ![v.z.parent.site.E,2^v.z.parent.site.a,v.z.parent.site.a,v.z.parent.u,NativeMesh.height v.z.parent.site.E v.z.parent.u,
    v.z.parent.p,v.ell*degree v.s,v.z.point.val.val,0,v.d,v.w]

theorem Sampled.rowFields (j:Fin 11):Prints Sampled.file (fun v=>tally (v.values j)):=by
  fin_cases j
  · exact Sampled.parentField 0
  · exact Sampled.pointField 2
  · exact Sampled.pointField 1
  · exact Sampled.pointField 0
  · exact Sampled.pointField 5
  · exact Sampled.parentField 6
  · exact Sampled.coordinates
  · exact (copy Sampled.file).first.second
  · exact constant _ []
  · exact Sampled.pointField 6
  · exact Sampled.pointField 7

theorem Sampled.equal_params (v:Sampled) (j:Fin v.d):Rows.args v.values j.val=(v.entry j).params:=by
  funext k;fin_cases k <;>rfl

attribute [local irreducible] Sampled.P Sampled.block Sampled.coords

theorem entry_record {q:NativeDfsOrigin.Table.Parent} (r:Entry q) (v:Fin 11→ℕ)
    (xs:ℕ→ℕ→FinitePrecision.Word (v 10)) (j:ℕ) (numbers:Rows.args v j=r.params)
    (data:words (v 10) (v 6) (xs j)=r.payload):
    Rows.body v xs j=r.source:=by
  unfold Rows.body Entry.source rawSource;rw [numbers,data]

theorem Sampled.body (v:Sampled) (j:Fin v.d):
    Rows.body v.values v.coords j.val=(v.entry j).source:=by
  apply entry_record (v.entry j) v.values v.coords j.val (v.equal_params j)
  rfl

theorem record_flat {q:NativeDfsOrigin.Table.Parent} (rs:List (Entry q)):
    recordFile rs=rs.flatMap (fun r=>Files.pair r.source []):=by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    rw [recordFile,List.flatMap_cons,←ih]
    simp [Files.pair,Relativized.Counter.Tagged.pairWord,List.append_assoc]

theorem Sampled.stream (v:Sampled):Rows.records v.values v.coords=recordFile (List.ofFn v.entry):=by
  rw [record_flat,List.ofFn_eq_map,List.flatMap_map]
  change (List.range v.d).flatMap _=_
  rw [←List.map_coe_finRange v.d,List.flatMap_map]
  apply List.flatMap_congr;intro j _
  exact congrArg (fun xs=>Files.pair xs []) (v.body j)

theorem Sampled.input_eq (v:Sampled):v.result=Rows.contents v.values v.coords:=by
  unfold Sampled.result Rows.contents Sampled.coords vectors NativeMoment.blocks
  rfl

theorem Sampled.collected:Prints Sampled.file (fun v=>recordFile (List.ofFn v.entry)):=by
  have input:Prints Sampled.file (fun v=>Rows.contents v.values v.coords):=Sampled.lagrange.congr Sampled.input_eq
  let hk:11≤252:=by decide
  have req:=Files.frame Sampled.file hk Sampled.values (fun v=>Rows.contents v.values v.coords) Sampled.rowFields input
  obtain ⟨D,o,F,A,e,clock,run_⟩:=Rows.ordinary
  exact (req.raw clock (fun v=>run_ v.values v.coords)).congr Sampled.stream

end Paper7.NativeDfsActive
#print axioms Paper7.NativeDfsActive.Sampled.collected

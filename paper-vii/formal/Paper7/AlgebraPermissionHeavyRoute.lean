import Paper7.AlgebraPermissionHeavyQuads
import Paper7.AlgebraPermissionMenuPhysical

/-! A single route with all active first pins in one full-word signature
and all second pins in another, on the original adaptive transcript. -/
namespace Paper7.PermissionHeavyRoute

open Finset CopyCuts TwoPrinted PhysicalCells HeavyWords SourceUnions PermissionMenuPhysical
  PermissionBundleFrame PermissionProbeTranscript PermissionPhysicalSecret PermissionSecretSurvivors
  PermissionRepairedPorts PermissionSelectedRepair PermissionRetainedModels PermissionSubcubeFactors
  PermissionHeavyQuads
open scoped Classical BigOperators

structure Witness {N K k u:ℕ} {A O:Type} (P:Program (Edge N) K O) (hist:Frame (Edge N) K×O)
    (root:Fin N) (label:Port N K→Word u A) (a b:Word u A) where
  cube:Cube (Fin k) (Port N K)
  separated:∀i,a i≠b i
  marks:∀i v,label (cube.pin (i,v))=(if v then b else a)
  fixed:∀x,inspect P blank (cube.inputs x)=hist
  models:∀x,countCNF root (cube.inputs x)=∏i,((x i false).toNat+(x i true).toNat)

variable {N:ℕ} {O:Type} {root:Fin N} {seed:Pins N→Bool}
  {A:O→Type} [∀o,Fintype (A o)] [∀o,DecidableEq (A o)] [∀o,Nonempty (A o)]
  (u v:O→ℕ) (geom:(o:O)→Layouts (u o) (v o) (A o) root seed) (side:O→Bool)

local instance (n:ℕ) : Nonempty (Fin (printedK n)) := Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies n)

theorem ordinary (large:40≤N) (logN:500000≤Nat.clog 2 N) (P:Program (Edge N) (printedK N) O)
    (reads:∀x,PermissionSecretThreshold.scale*(domain (inspect P blank x).1).card≤N*(N-1)*printedK N)
    (valid:∀x,let o:=(inspect P blank x).2;Valid (geom o) (side o) ∧
      480*Fintype.card (Alphabet (A o) (side o))^(width (u o) (v o) (side o)+1)≤N-1) :
    ∃z:CycleCompletion.Spanning (Fin N),let hist:=online P blank (law (physical N) z)
      let o:=hist.2
      let w:=width (u o) (v o) (side o)
      let E:=Alphabet (A o) (side o)
      let W:=Fintype.card E^(w+1)
      ∀core:Finset (Fin N),1000*core.card≤N →
      ∃a b:Word w E,Nonempty (Witness (k:=number N W) P hist root (word (geom o) (side o)) a b) ∧
        N≤961*W*number N W := by
  obtain ⟨z,_,small,_,_,same,mass⟩:=PermissionSecretSurvivors.ordinary P (PrintedWidths.positive_copies _) (by omega) reads
  let hist:=online P blank (law (physical N) z)
  let o:=hist.2
  let E:=Alphabet (A o) (side o)
  let w:=width (u o) (v o) (side o)
  let W:=Fintype.card E^(w+1)
  let k:=number N W
  let label:=word (geom o) (side o)
  let s:=frame P z
  have h:=valid (cube hist.1 (fun _=>true))
  have eq:=congrArg Prod.snd (same (fun _=>true)).1
  change (inspect P blank (cube hist.1 (fun _=>true))).2=hist.2 at eq
  dsimp only at h
  rw [eq] at h
  have wp:0<W:=pow_pos Fintype.card_pos _
  obtain ⟨size,_,growth,_⟩:=parameters wp h.2
  obtain ⟨_,balance,cap⟩:=marginal (geom o) logN (by omega) (side o) h.1
  refine ⟨z,fun core hc=>?_⟩
  let D:=removed s z core
  let S:=PermissionRepairedPorts.S s D
  obtain ⟨a,b,apart,fit,σ,marks,pins⟩:=PermissionHeavyQuads.ordinary S label (cost (side o)) (mass core hc).le cap balance h.2
  let I:=selected fit σ marks s D
  have all_ (i:Fin k):i∈I:=mem_filter.mpr ⟨mem_univ _,(pins i false).1,(pins i true).1⟩
  let lift:Fin k≃I:=⟨fun i=>⟨i,all_ i⟩,Subtype.val,fun _=>rfl,fun _=>rfl⟩
  obtain ⟨x,history,live,frozen,models⟩:=PermissionRetainedModels.original root P z fit σ marks core
    (PrintedWidths.positive_copies N) large small hc size
  let cube:Cube (Fin k) (Ports N):=⟨fun t=>pin fit σ marks t.1 t.2,fun b=>x (fun i=>b i.val),
    fun b t=>live (fun i=>b i.val) (lift t.1) t.2,
    fun x' y' p off=>frozen _ _ p (fun i v=>off (i.val,v))⟩
  refine ⟨a,b,⟨⟨cube,apart,fun i v=>(pins i v).2,fun b=>history _,fun b=>?_⟩⟩,growth⟩
  exact (models (fun i=>b i.val)).trans (lift.symm.prod_comp (fun i=>(b i false).toNat+(b i true).toNat))

#print axioms ordinary
end Paper7.PermissionHeavyRoute

import Paper7.AlgebraPermissionCoreAdaptive
import Paper7.AlgebraPermissionMenuPhysical
import Paper7.AlgebraPermissionBridgePlantedCore

/-! Keep every signed growing-menu margin on the very same physical
subcube that contains any subsequently supplied bounded-degree graph.
The underlying retained sample is unchanged when filling the arena. -/
namespace Paper7.PermissionMenuCore
open Finset CopyCuts CycleCompletion HeavyWords TwoPrinted PhysicalCells PermissionBundleFrame PermissionProbeTranscript
  PermissionPhysicalSecret PermissionPureVertices PermissionSecretSurvivors PermissionSelectedRepair
  PermissionRepairedPorts PermissionRetainedModels PermissionCoreFamily PermissionMenuSchedule PermissionMenuPhysical
open scoped Classical

local instance (n:ℕ) : Nonempty (Fin (printedK n)):=Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies n)
variable {N:ℕ} {O G:Type} [Fintype G] [Nonempty G] {A:O→G→Type}
  [∀o g,Fintype (A o g)] [∀o g,DecidableEq (A o g)] [∀o g,Nonempty (A o g)]
  (w:O→G→ℕ)(words:(o:O)→(g:G)→Ports N→Word (w o g) (A o g)) (q:O→ℕ)(root:Fin N)

def Restriction (P:Program (Edge N) (printedK N) O)(z:Spanning (Fin N)):Prop:=
  let h:=hist P z
  ∃R:Finset (Fin N),R.card=N/1000 ∧ (∀x∈R,x∉avoided h.1 z) ∧ ∃a d:R,a≠d ∧
  ∃U:(g:G)→Fin (w h.2 g+1)→Finset (A h.2 g),
  let C:=PermissionMenuWords.cut (w h.2) (words h.2) U
  ∃I:Finset (Fin (N/20)),N/20≤2*I.card ∧ ∃F:Family (I:=I) P h root R a d,∃orient:I→Bool,
    ∀i,(margin N (Fintype.card G) (w h.2 i.1+1):ℚ)≤|BangCore.dot (AnalysisSplit.vec
        (fun j x=>C j (F.pins (.inl (x,false)))) (fun j x=>C j (F.pins (.inl (x,true)))) i) (BangCore.bitSign ∘ orient)| ∧
      N≤4000000000*Fintype.card G*margin N (Fintype.card G) (w h.2 i.1+1)*(w h.2 i.1+1).sqrt

theorem sampled (cost:O→G→ℕ)(large:10000≤N) (P:Program (Edge N) (printedK N) O)
    (reads:∀x,PermissionSecretThreshold.scale*(domain (inspect P blank x).1).card≤N*(N-1)*printedK N)
    (valid:∀x,PermissionMenuWitness.Valid w words cost q (inspect P blank x).2):
    ∃z:Spanning (Fin N),Restriction w words root P z:=by
  obtain ⟨z,small,sampled_⟩:=PermissionMenuWitness.sample w words cost q (by omega) P reads valid
  let s:=frame P z
  let h:=hist P z
  obtain ⟨R,size,pure,A₀,inA,D₀,inD,distinct⟩:=PermissionCoreTrailer.arena s z large small
  let a:R:=⟨A₀,inA⟩;let d:R:=⟨D₀,inD⟩
  have ad:a≠d:=fun eq=>distinct (congrArg Subtype.val eq)
  obtain ⟨U,σ,marks,nKept,all_⟩:=sampled_ R (by omega)
  let fit:6*(N/20)≤N:=by omega
  let D:=removed s z R
  let I:=selected fit σ marks s D
  let C:=PermissionMenuWords.cut (w h.2) (words h.2) U
  obtain ⟨F,pins⟩:=PermissionCoreSample.sampled root P z fit σ marks R a d (PrintedWidths.positive_copies _) large small size ad pure (le_refl _)
  refine ⟨z,R,size,pure,a,d,ad,U,I,nKept,F,fun i=>(marks i.val).2,fun i=>⟨?_,(all_ i).2⟩⟩
  simp only [pins]
  exact (all_ i).1.trans_eq (congrArg abs (PermissionAdaptiveWitness.score C s D fit σ marks i))

variable {B:O→G→Type} [∀o i,Fintype (B o i)] [∀o i,DecidableEq (B o i)] [∀o i,Nonempty (B o i)]
    {seed:Pins N→Bool} (mu du:O→G→ℕ) (geom:(o:O)→(i:G)→Layouts (mu o i) (du o i) (B o i) root seed)
    (side:O→G→Bool)

theorem ordinary (large:10000≤N) (logN:500000≤Nat.clog 2 N)(P:Program (Edge N) (printedK N) O)
    (reads:∀x,PermissionSecretThreshold.scale*(domain (inspect P blank x).1).card≤N*(N-1)*printedK N)
    (valid:∀x,let o:=(inspect P blank x).2;ready N (Fintype.card G) (q o) ∧
      ∀i,width (mu o i) (du o i) (side o i)+1≤q o ∧ Valid (geom o i) (side o i)):
    ∃z:Spanning (Fin N),Restriction
      (fun o i=>width (mu o i) (du o i) (side o i)) (fun o i=>word (geom o i) (side o i)) root P z:=by
  apply sampled _ _ q root (fun o i=>cost (side o i)) large P reads
  intro x
  let o:=(inspect P blank x).2
  obtain ⟨sched,local_⟩:=valid x
  exact ⟨sched,fun i=>⟨(local_ i).1,marginal (geom o i) logN (by omega) (side o i) (local_ i).2⟩⟩

#print axioms sampled
#print axioms ordinary
end Paper7.PermissionMenuCore

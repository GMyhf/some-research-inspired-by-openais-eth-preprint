import Paper7.AlgebraPermissionMenuRetained
import Paper7.AlgebraPermissionMenuWords
import Paper7.AlgebraPermissionAdaptiveWitness

/-! A single original-CNF restriction for a whole growing menu. The
returned menu, its alphabets and its widths may depend on the complete
preprocessing transcript. All coordinate cuts are native symbol unions. -/
namespace Paper7.PermissionMenuWitness

open Finset CopyCuts HeavyWords TwoPrinted PhysicalCells PermissionBundleFrame
  PermissionProbeTranscript PermissionPhysicalSecret PermissionSecretSurvivors PermissionEligiblePins
  PermissionRepairedPorts PermissionSelectedRepair PermissionRetainedModels PermissionAdaptiveWitness
  PermissionSubcubeFactors PermissionMenuSchedule SourceUnions
open scoped Classical BigOperators

variable {N:ℕ} {O G:Type} [Fintype G] [Nonempty G]
  {A:O→G→Type} [∀o g,Fintype (A o g)] [∀o g,DecidableEq (A o g)] [∀o g,Nonempty (A o g)]
  (u:O→G→ℕ) (word:(o:O)→(g:G)→Ports N→Word (u o g) (A o g))
  (cost:O→G→ℕ) (q:O→ℕ) (root:Fin N)

local instance (n:ℕ) : Nonempty (Fin (printedK n)) := Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies n)

def Valid (o:O) : Prop :=
  ready N (Fintype.card G) (q o) ∧ ∀g, u o g+1≤q o ∧ cost o g≤37 ∧
    1000*cost o g≤891*Fintype.card (A o g) ∧
    ∀w,Fintype.card (A o g)^(u o g+1)*size (word o g) w≤cost o g*Fintype.card (Ports N)

omit [Nonempty G] in
theorem coordinate_count (u:G→ℕ) {q:ℕ} (h:∀g,u g+1≤q) :
    Fintype.card ((g:G)×Fin (u g+1))≤Fintype.card G*q := by
  simp only [Fintype.card_sigma,Fintype.card_fin]
  exact (sum_le_sum (fun g _=>h g)).trans_eq (by simp)

theorem sample (large:40≤N) (P:Program (Edge N) (printedK N) O)
    (reads:∀x,PermissionSecretThreshold.scale*(domain (inspect P blank x).1).card≤N*(N-1)*printedK N)
    (valid:∀x,Valid u word cost q (inspect P blank x).2) :
    ∃z:CycleCompletion.Spanning (Fin N),let hist:=online P blank (law (physical N) z)
      PermissionPureVertices.beta*(PermissionSecretSurvivors.avoided hist.1 z).card≤9*N ∧
      ∀core:Finset (Fin N),1000*core.card≤N →
      ∃U:(g:G)→Fin (u hist.2 g+1)→Finset (A hist.2 g),
      ∃σ:Equiv.Perm (Fin N),∃marks:Fin (N/20)→PairRounding.Option (Fin (printedK N)),
        let fit:6*(N/20)≤N:=by omega
        let D:=removed hist.1 z core
        let S:=PermissionRepairedPorts.S hist.1 D
        let C:=PermissionMenuWords.cut (u hist.2) (word hist.2) U
        N/20≤2*(selected fit σ marks hist.1 D).card ∧ ∀i,
        (margin N (Fintype.card G) (u hist.2 i.1+1):ℚ)≤|PermissionRetainedQuads.signed SixPorts.physical S C fit σ marks i| ∧
        N≤4000000000*Fintype.card G*margin N (Fintype.card G) (u hist.2 i.1+1)*(u hist.2 i.1+1).sqrt := by
  obtain ⟨z,_,small,_,_,same,mass⟩ := PermissionSecretSurvivors.ordinary P (PrintedWidths.positive_copies N) (by omega) reads
  let hist:=online P blank (law (physical N) z)
  have good:Valid u word cost q hist.2 := by
    have a:=valid (cube hist.1 (fun _=>true))
    have eq:=congrArg Prod.snd (same (fun _=>true)).1
    change (inspect P blank (cube hist.1 (fun _=>true))).2=hist.2 at eq
    rwa [eq] at a
  let o:=hist.2
  let W(g:G):=u o g+1
  have upper (g:G):W g≤q o := (good.2 g).1
  have qp : 0<q o := (Nat.succ_pos _).trans_le (upper (Classical.arbitrary G))
  refine ⟨z,small,fun core hc=>?_⟩
  let s:=frame P z
  let D:=removed s z core
  let S:=PermissionRepairedPorts.S s D
  have high:99*Fintype.card (Ports N)<100*S.card := mass core hc
  letI : Nonempty S:=Fintype.card_pos_iff.mp (by rw [Fintype.card_coe];omega)
  obtain ⟨U,b,bb,cov⟩:=PermissionMenuWords.common (u o) (word o) S high.le (cost o)
    (fun g=>(good.2 g).2.1) (fun g=>(good.2 g).2.2.2) (fun g=>(good.2 g).2.2.1)
  let C:=PermissionMenuWords.cut (u o) (word o) U
  let fit:6*(N/20)≤N:=by omega
  obtain ⟨σ,marks,nKept,all_⟩:=PermissionMenuRetained.attain SixPorts.physical S b C
    (fun i=>W i.1) Fintype.card_pos qp large good.1 (coordinate_count (u o) upper)
    (fun i=>⟨Nat.succ_pos _,upper i.1⟩) high.le bb cov
  exact ⟨U,σ,marks,nKept,all_⟩

theorem ordinary (large:40≤N) (P:Program (Edge N) (printedK N) O)
    (reads:∀x,PermissionSecretThreshold.scale*(domain (inspect P blank x).1).card≤N*(N-1)*printedK N)
    (valid:∀x,Valid u word cost q (inspect P blank x).2) :
    ∃z:CycleCompletion.Spanning (Fin N),let hist:=online P blank (law (physical N) z)
      ∀core:Finset (Fin N),1000*core.card≤N →
      ∃U:(g:G)→Fin (u hist.2 g+1)→Finset (A hist.2 g),
        Nonempty (Choice P hist root (PermissionMenuWords.cut (u hist.2) (word hist.2) U)
          (fun i=>margin N (Fintype.card G) (u hist.2 i.1+1))) ∧
        ∀g,N≤4000000000*Fintype.card G*margin N (Fintype.card G) (u hist.2 g+1)*(u hist.2 g+1).sqrt := by
  obtain ⟨z,small,sampled⟩:=sample u word cost q large P reads valid
  let hist:=online P blank (law (physical N) z)
  let o:=hist.2
  refine ⟨z,fun core hc=>?_⟩
  obtain ⟨U,σ,marks,nKept,all_⟩:=sampled core hc
  let fit:6*(N/20)≤N:=by omega
  let s:=frame P z
  let D:=removed s z core
  let C:=PermissionMenuWords.cut (u o) (word o) U
  let I:=selected fit σ marks s D
  obtain ⟨x,fixed,live,frozen,models⟩:=PermissionRetainedModels.original root P z fit σ marks core
    (PrintedWidths.positive_copies _) large small hc (le_refl _)
  let cube:Cube I (Ports N):=⟨fun t=>pin fit σ marks t.1.val t.2,x,
    fun b t=>live b t.1 t.2,fun x' y' p h=>frozen x' y' p (fun i b=>h (i,b))⟩
  refine ⟨U,⟨⟨I,nKept,cube,fun i=>(marks i.val).2,fixed,models,fun i=>?_⟩⟩,
    fun g=>(all_ ⟨g,0⟩).2⟩
  exact (all_ i).1.trans_eq (congrArg abs (score C s D fit σ marks i))

#print axioms coordinate_count
#print axioms sample
#print axioms ordinary
end Paper7.PermissionMenuWitness

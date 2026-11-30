import SharpFlowerLeafSenderScope
import ClauseSatisfies

set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.LeafRenderer
open Paper7 Paper7.MainSparse CanonicalStreamExact CanonicalSource
open SharpETH.GeneralSender.ClauseBank

private def slotCode {n : ℕ} (c : Fin (2*n)) : {z : ℕ // z/2<n} :=
  ⟨c.val,by have h:=c.isLt;omega⟩

private def slotRows (x : BareRaw) : List (List {z : ℕ // z/2<x.vars}) :=
  x.rows.map (fun C=>(typedCodes ⟨x.vars,C⟩).map slotCode)

private theorem slotRows_codes (x : BareRaw) :
    (slotRows x).map (List.map Subtype.val)=codesRows x := by
  unfold slotRows codesRows
  rw [List.map_map]
  apply List.map_congr_left
  intro C _
  rw [Function.comp_apply,List.map_map]
  exact typed_vals ⟨x.vars,C⟩

/-- The sender's semantic table on exactly the bytes actually rendered by
the outer solver. The row-ID width w is only a semantic index parameter
here; no external rank/width/table word is being supplied. -/
def bank {k : ℕ} (x : Legal (k:=k)) (w : ℕ)
    (h : LeafBypass.Continue (normalized x.leafDecode)) : BankContext k where
  n := x.vars
  w := w
  clauses := slotRows (normalized x.leafDecode)
  bound := by
    intro C hC
    have p := every_source_width x (C.map Subtype.val) (by
      rw [←slotRows_codes]
      exact List.mem_map.mpr ⟨C,hC,rfl⟩)
    simpa only [List.length_map] using p.2
  inhabitedBank := by
    have p := (LeafBypass.continue_positive (normalized x.leafDecode) h).2.1
    simpa only [slotRows,List.length_map] using p

theorem bank_source {k : ℕ} (x : Legal (k:=k)) (w : ℕ)
    (h : LeafBypass.Continue (normalized x.leafDecode)) :
    SharpUpper.Canonical.source x.vars ((bank x w h).clauses.map (List.map Subtype.val)) =
      SharpUpper.Canonical.source x.vars (codesRows (normalized x.leafDecode)) := by
  change SharpUpper.Canonical.source x.vars ((slotRows (normalized x.leafDecode)).map (List.map Subtype.val)) = _
  rw [slotRows_codes]

private def assignment {n : ℕ} (A : Finset (Fin n)) : Fin n→Bool :=
  fun i=>decide (i∈A)

private def assignmentEquiv (n : ℕ) : Finset (Fin n) ≃ (Fin n→Bool) where
  toFun:=assignment
  invFun:=fun a=>Finset.univ.filter (fun i=>a i=true)
  left_inv:=by
    intro A
    ext i
    simp [assignment]
  right_inv:=by
    intro a
    funext i
    cases z:a i <;> simp [assignment,z]

private theorem eval_slot_code {n : ℕ} (A : Finset (Fin n)) (c : Fin (2*n)) :
    evalLiteral A (slotCode c)=true ↔
      let l := (Polarity.sourceName n).symm c
      assignment A l.1=l.2 := by
  let l := (Polarity.sourceName n).symm c
  have eq : Polarity.sourceName n l=c := Equiv.apply_symm_apply _ _
  change evalLiteral A (slotCode c)=true ↔ assignment A l.1=l.2
  rw [←eq]
  rcases q:l with ⟨i,b⟩
  cases b
  · simp only [Polarity.sourceFalse]
    have dh : (evenLit i).val/2=i.val := by change (i.val+i.val)/2=_;omega
    have ph : (evenLit i).val%2≠1 := by change (i.val+i.val)%2≠1;omega
    have i' : (⟨(evenLit i).val/2,(slotCode (evenLit i)).prop⟩ : Fin n)=i := Fin.ext dh
    unfold evalLiteral
    change ((decide ((⟨(evenLit i).val/2,(slotCode (evenLit i)).prop⟩ : Fin n)∈A)) ==
      decide ((evenLit i).val%2=1))=true ↔ assignment A i=false
    simp [i',ph,assignment]
  · simp only [Polarity.sourceTrue]
    have dh : (oddLit i).val/2=i.val := by change (i.val+i.val+1)/2=_;omega
    have ph : (oddLit i).val%2=1 := by change (i.val+i.val+1)%2=1;omega
    have i' : (⟨(oddLit i).val/2,(slotCode (oddLit i)).prop⟩ : Fin n)=i := Fin.ext dh
    unfold evalLiteral
    change ((decide ((⟨(oddLit i).val/2,(slotCode (oddLit i)).prop⟩ : Fin n)∈A)) ==
      decide ((oddLit i).val%2=1))=true ↔ assignment A i=true
    simp [i',ph,assignment]

private theorem row_is_same {n : ℕ} (C : Finset (Fin (2*n))) (A : Finset (Fin n)) :
    (∃ c∈((typedCodes ⟨n,C⟩).map slotCode),evalLiteral A c=true) ↔
      sat (assignment A) (transportClause (actualLitEquiv n) C) := by
  rw [←semantics ⟨n,C⟩]
  constructor
  · rintro ⟨c,mc,hc⟩
    obtain ⟨i,mi,rfl⟩:=List.mem_map.mp mc
    exact ⟨(Polarity.sourceName n).symm i,
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,mi,rfl⟩),(eval_slot_code A i).mp hc⟩
  · rintro ⟨l,ml,hl⟩
    obtain ⟨i,mi,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ml)
    exact ⟨slotCode i,List.mem_map.mpr ⟨i,mi,rfl⟩,(eval_slot_code A i).mpr hl⟩

theorem bank_models {k : ℕ} (x : Legal (k:=k)) (w : ℕ)
    (h : LeafBypass.Continue (normalized x.leafDecode)) (A : Finset (Fin x.vars)) :
    (bank x w h).Satisfies A ↔ models x.form (assignment A) := by
  let n := normalized x.leafDecode
  rw [←x.leafDecode_form]
  change (∀ C∈slotRows n, ∃ c∈C, evalLiteral A c=true) ↔
    models (relabelRows n.rows) (assignment A)
  constructor
  · intro s C hC
    let U := C.map (actualLitEquiv x.vars).symm.toEmbedding
    have eq : transportClause (actualLitEquiv x.vars) U=C := clause_roundtrip C
    have m : U∈n.rows := (relabel_mem n.rows U).mp (eq.symm ▸ hC)
    have p := s _ (List.mem_map.mpr ⟨U,m,rfl⟩)
    exact eq ▸ (row_is_same U A).mp p
  · intro s C m
    obtain ⟨U,hU,rfl⟩:=List.mem_map.mp m
    exact (row_is_same U A).mpr (s _ ((relabel_mem n.rows U).mpr hU))

/-- The BankContext value printed after an exact solver is the same count
as the outer leaf, including per-assignment preservation of both signs. -/
theorem bank_count {k : ℕ} (x : Legal (k:=k)) (w : ℕ)
    (h : LeafBypass.Continue (normalized x.leafDecode)) :
    (bank x w h).satCount = weight x.form (fun _=>(1:ℕ)) := by
  classical
  rw [initial_satisfied_count]
  have p : ((Finset.univ.filter (bank x w h).Satisfies).map (assignmentEquiv x.vars).toEmbedding) =
      (Finset.univ.filter (models x.form)) := by
    ext a
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,
      Equiv.toEmbedding_apply,bank_models]
    constructor
    · rintro ⟨A,hA,e⟩
      change assignment A=a at e
      exact e ▸ hA
    · intro hA
      refine ⟨(assignmentEquiv x.vars).symm a,?_,Equiv.apply_symm_apply _ _⟩
      change models x.form ((assignmentEquiv x.vars) ((assignmentEquiv x.vars).symm a))
      rwa [Equiv.apply_symm_apply]
  rw [←Finset.card_map (f:=(assignmentEquiv x.vars).toEmbedding),p]
  unfold weight
  rw [←Finset.sum_filter]
  simp

#print axioms bank_source
#print axioms bank_models
#print axioms bank_count
end ETHSharpOuter.SparseDfs.Flower.LeafRenderer



import Paper7.QuantumSamplerPhysicalEvents

/-! A stable ordinary output file identifies both the complete measured
word and the final position of the physical one-way random head. -/
namespace Paper7.QuantumSamplingBranch
open QuantumFairPhysical
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open CircuitLanguages.Preparation.Scratch.Map
open NativeDfsControl NativeDfsControl.Exchange NativeDfsControl.Exchange.Controller

theorem cells_identify (x y:List Bool) (eq_:∀i:ℕ,∀b:Fin 2,cell x i b=cell y i b):x=y:=by
  have tests (j:ℕ):decide (j<x.length)=decide (j<y.length):=by
    simpa only [Exchange.live] using eq_ j 1
  apply List.ext_getElem
  · by_contra h
    rcases Nat.lt_or_gt_of_ne h with a|a
    · simpa [a] using tests x.length
    · simpa [a] using tests y.length
  · intro j hx hy
    simpa [data_cell,List.getElem?_eq_getElem hx,List.getElem?_eq_getElem hy] using eq_ j 0

theorem pairs_identify (x y:List Bool) (eq_:pairs x=pairs y):x=y:=by
  induction x generalizing y with
  | nil=>cases y <;>simp_all [pairs]
  | cons b x ih=>
    cases y with
    | nil=>simp [pairs] at eq_
    | cons a y=>
      have h:b=a ∧ pairs x=pairs y:=by simpa [pairs] using eq_
      rw [h.1,ih _ h.2]

theorem terminal_identifies (D:Decider) (o:Fin D.k) (x y:List Bool) (a b:ℕ)
    (same:terminal D o x a=terminal D o y b):x=y ∧ a=b:=by
  have ht (i:ℕ) (j:Fin 2):cell (Controller.source true (true::x)) i j=cell (Controller.source true (true::y)) i j:=by
    have e:=congrArg (fun s:PhysicalState D o=>s.tape (slot D.k 0) i j) same
    change filePair _ [] (slot D.k 0) i j=filePair _ [] (slot D.k 0) i j at e
    simpa only [uploaded,show (slot D.k 0).val=0 from rfl,if_true] using e
  have f:=cells_identify _ _ ht
  change pairs (true::true::x)++[false]=pairs (true::true::y)++[false] at f
  have p:=pairs_identify _ _ (List.append_cancel_right f)
  exact ⟨List.cons.inj (List.cons.inj p).2 |>.2,congrArg State.coinHead same⟩

theorem emitted_unique (D:Decider) (o:Fin D.k) (w:ℕ→Bool) (root:PhysicalState D o) (x y:List Bool) (a b:ℕ)
    (left:Emitted D o w root x a) (right:Emitted D o w root y b):x=y ∧ a=b:=by
  obtain ⟨v,h⟩:=left;obtain ⟨u,g⟩:=right
  apply terminal_identifies D o x y a b
  rw [←h u,Nat.add_comm, g v]
#print axioms emitted_unique
end Paper7.QuantumSamplingBranch

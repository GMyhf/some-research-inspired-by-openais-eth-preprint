import Paper7.OrdinaryMenuThresholdHost

/-! The only counted observations are additional binary answers. Any
amount of deterministic processing of the common public data can be
absorbed into the next queried address or the returned leaf. -/
noncomputable section
namespace Paper7.OrdinaryMenuThreshold
open DefinitionalCNF
open scoped Classical
inductive Binary (I:Type)
  | done (v:ℕ)
  | read (address:I) (zero one:Binary I)
namespace Binary
variable {I:Type}
def depth:Binary I→ℕ
  | .done _=>0
  | .read _ z o=>max z.depth o.depth+1
def values:Binary I→List ℕ
  | .done v=>[v]
  | .read _ z o=>z.values++o.values
def result (ask:I→Bool):Binary I→ℕ
  | .done v=>v
  | .read i z o=>if ask i then o.result ask else z.result ask
theorem occurs (t:Binary I) (ask:I→Bool):t.result ask∈t.values:=by
  induction t with
  | done v=>simp [result,values]
  | read i z o hz ho=>simp only [result,values,List.mem_append];split <;>simp_all
theorem capacity (t:Binary I):t.values.length≤2^t.depth:=by
  induction t with
  | done v=>simp [values,depth]
  | read i z o hz ho=>
    change (z.values++o.values).length≤2^(max z.depth o.depth+1)
    rw [List.length_append,pow_succ]
    have a:=hz.trans (Nat.pow_le_pow_right (by decide:0<2) (le_max_left z.depth o.depth))
    have b:=ho.trans (Nat.pow_le_pow_right (by decide:0<2) (le_max_right z.depth o.depth))
    omega
theorem necessary {n:ℕ} (t:Binary I) (reply:Fin (2^n)→I→Bool)
    (exact_:∀B,t.result (reply B)=Nat.card (models (FiniteThreshold.digits n B.val))):n≤t.depth:=by
  have included:Finset.range (2^n)⊆t.values.toFinset:=by
    intro k hk
    let B:Fin (2^n):=⟨k,Finset.mem_range.mp hk⟩
    have h:=t.occurs (reply B);rw [exact_ B,each] at h;exact List.mem_toFinset.mpr h
  have bound:=((Finset.card_le_card included).trans (List.toFinset_card_le _)).trans t.capacity
  simp only [Finset.card_range] at bound
  exact (Nat.pow_le_pow_iff_right (by decide:1<2)).mp bound
end Binary

def joined {X Y:Type} (A:CNF X) (B:CNF Y):CNF (X⊕Y):=rename Sum.inl A++rename Sum.inr B
abbrev Model {X:Type} (A:CNF X):={u:X→Bool//Holds A u}
def product {X Y:Type} (A:CNF X) (B:CNF Y):Model (joined A B)≃Model A×Model B where
  toFun x:=by
    have h:=(holds_append _ _ _).mp x.property
    exact (⟨x.val∘Sum.inl,(holds_rename _ _ _).mp h.1⟩,⟨x.val∘Sum.inr,(holds_rename _ _ _).mp h.2⟩)
  invFun x:=⟨Sum.elim x.1.val x.2.val,(holds_append _ _ _).mpr
    ⟨(holds_rename _ _ _).mpr x.1.property,(holds_rename _ _ _).mpr x.2.property⟩⟩
  left_inv x:=by apply Subtype.ext;funext i;cases i <;>rfl
  right_inv _:=rfl

theorem combined {Y:Type} {n:ℕ} (b:Fin n→Bool) (H:CNF Y):
    Nat.card (Model (joined (formula b) H))=FiniteThreshold.number b*Nat.card (Model H):=by
  rw [Nat.card_congr (product (formula b) H),Nat.card_prod];exact congrArg (·*_) (original b)
end Paper7.OrdinaryMenuThreshold
#print axioms Paper7.OrdinaryMenuThreshold.Binary.necessary
#print axioms Paper7.OrdinaryMenuThreshold.combined

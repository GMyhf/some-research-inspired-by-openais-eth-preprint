import Paper7.GlobalLayoutTransport
import Paper7.AlgebraClauseHost

/-! Every extra component is one actual positive unit, with separate clause
and variable rows, two named half-wires and their common equality column.
Disjoint whole-component swaps inject all k-bit strings into named packings. -/
noncomputable section
namespace Paper7.GlobalLayout.Rename
open NativeNetwork SourceHost NativePackets NativeTiles
open scoped Classical BigOperators
variable {R U:Type} [CommRing R] [Fintype U]

def unitAuto (π:Equiv.Perm U):Auto (forced R U) where
  edge:=Equiv.prodCongr π (Equiv.refl Bool)
  left:=Equiv.prodCongr π (Equiv.refl Bool)
  right:=π
  left_at _:=rfl
  right_at _:=rfl
  ltable v x:=by cases v with | mk i j=>simp [forced,Function.comp_def]
  rtable i x:=by simp [forced,Function.comp_def]

def extend {F:Net R} (N:Net R) (A:Auto F):Auto (disjoint N F) where
  edge:=Equiv.sumCongr (Equiv.refl _) A.edge
  left:=Equiv.sumCongr (Equiv.refl _) A.left
  right:=Equiv.sumCongr (Equiv.refl _) A.right
  left_at e:=by cases e with | inl=>rfl | inr e=>exact congrArg Sum.inr (A.left_at e)
  right_at e:=by cases e with | inl=>rfl | inr e=>exact congrArg Sum.inr (A.right_at e)
  ltable v x:=by cases v with
                 | inl=>rfl
                 | inr v=>exact A.ltable v (x∘Sum.inr)
  rtable v x:=by cases v with
                 | inl=>rfl
                 | inr v=>exact A.rtable v (x∘Sum.inr)

def exchange {k:ℕ} (bits:Fin k→Bool):Equiv.Perm (Fin k×Bool) where
  toFun u:=(u.1,xor (bits u.1) u.2)
  invFun u:=(u.1,xor (bits u.1) u.2)
  left_inv u:=by rcases u with ⟨i,t⟩;cases h:bits i <;>cases t <;>simp [h]
  right_inv u:=by rcases u with ⟨i,t⟩;cases h:bits i <;>cases t <;>simp [h]

def pairs (U:Type) [Fintype U] (k:ℕ) (hk:2*k≤Fintype.card U):
    U≃(Fin k×Bool)⊕Fin (Fintype.card U-2*k):=Fintype.equivOfCardEq (by
      simp [Fintype.card_sum,Fintype.card_prod];omega)

def perm (U:Type) [Fintype U] {k:ℕ} (hk:2*k≤Fintype.card U) (bits:Fin k→Bool):Equiv.Perm U:=
    (pairs U k hk).trans ((Equiv.sumCongr (exchange bits) (Equiv.refl _)).trans (pairs U k hk).symm)

theorem perm_injective {k:ℕ} (hk:2*k≤Fintype.card U):Function.Injective (perm U hk):=by
  intro f g h;funext i
  let e:=pairs U k hk
  have eq_:=congrArg (fun t:Equiv.Perm U=>e (t (e.symm (.inl (i,false))))) h
  change e (e.symm ((Equiv.sumCongr (exchange f) (Equiv.refl _)) (e (e.symm (.inl (i,false))))))=
    e (e.symm ((Equiv.sumCongr (exchange g) (Equiv.refl _)) (e (e.symm (.inl (i,false)))))) at eq_
  simpa [exchange] using eq_

def family (N:Net R) (U:Type) [Fintype U] {k a b:ℕ} (hk:2*k≤Fintype.card U)
    (F:Packing (disjoint N (forced R U)) a b) (bits:Fin k→Bool):Packing (disjoint N (forced R U)) a b:=
    packing (extend N (unitAuto (perm U hk bits))) F

theorem injective (N:Net R) (U:Type) [Fintype U] {k a b:ℕ} (hk:2*k≤Fintype.card U) (F:Packing (disjoint N (forced R U)) a b):
    Function.Injective (family N U hk F):=by
  intro u v h
  apply perm_injective hk
  have eq_:=named F _ _ h
  apply Equiv.ext;intro i
  have ee:=congrArg (fun x:Equiv.Perm (disjoint N (forced R U)).E=>x (Sum.inr (i,false))) eq_
  exact congrArg Prod.fst (Sum.inr.inj ee)

theorem choices (N:Net R) (U:Type) [Fintype U] {k a b:ℕ} (hk:2*k≤Fintype.card U) (F:Packing (disjoint N (forced R U)) a b):
    Nat.card (Set.range (family N U hk F))=2^k:=by
  have eq_:=Nat.card_congr (Equiv.ofInjective _ (injective N U hk F)).symm
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using eq_

/-- The formatter may choose any input functions as its public name bits.
The value recovered from a named packing is a left inverse on the range. -/
def message (N:Net R) (U:Type) [Fintype U] {k a b:ℕ} (hk:2*k≤Fintype.card U) (F:Packing (disjoint N (forced R U)) a b):
    Set.range (family N U hk F)→(Fin k→Bool):=(Equiv.ofInjective _ (injective N U hk F)).symm

theorem read_message {X:Type} (N:Net R) (U:Type) [Fintype U] {k a b:ℕ} (hk:2*k≤Fintype.card U)
    (F:Packing (disjoint N (forced R U)) a b) (what:X→Fin k→Bool) (x:X):
    message N U hk F ⟨family N U hk F (what x),⟨what x,rfl⟩⟩=what x:=(Equiv.ofInjective _ (injective N U hk F)).symm_apply_apply _

end Paper7.GlobalLayout.Rename
#print axioms Paper7.GlobalLayout.Rename.choices
#print axioms Paper7.GlobalLayout.Rename.read_message

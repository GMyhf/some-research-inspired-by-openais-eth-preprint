import Paper7.AlgebraPermissionGaussianRun
import Paper7.AlgebraPermissionGaussianSignedWord
import Mathlib.Data.List.OfFn

/-! A first-hit flag is the precise public row-order pivot policy
used in fraction-free elimination. The terminating empty-column case
and every candidate row are detected from the original word bits. -/
namespace Paper7.PermissionGaussianPivotBits
open PermissionGaussianRun PermissionGaussianSchur PermissionGaussianMinors FinitePrecision

def seen (p:ℕ→Bool):ℕ→Bool
  | 0=>false
  | i+1=>seen p i||p i

def flag (p:ℕ→Bool) (i:ℕ):Bool:=p i && !(seen p i)

theorem exists_ (p:ℕ→Bool) (i:ℕ):seen p i=true ↔ ∃ r < i, p r=true:=by
  induction i with
  | zero=>simp [seen]
  | succ i ih=>
    rw [seen,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨r,h,eq⟩|eq)
      · exact ⟨r,by omega,eq⟩
      · exact ⟨i,by omega,eq⟩
    · rintro ⟨r,h,eq⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with lt|rfl
      · exact .inl ⟨r,lt,eq⟩
      · exact .inr eq

theorem first_ (p:ℕ→Bool) (i:ℕ):flag p i=true ↔ p i=true ∧ ∀ r < i, p r=false:=by
  simp only [flag,Bool.and_eq_true,Bool.not_eq_true']
  apply and_congr_right;intro _
  change seen p i=false ↔ _
  rw [←Bool.not_eq_true,exists_];push_neg;simp

def pred_ (A:ZSquare (n+1)) (i:ℕ):Bool:=if h:i<n+1 then decide (A ⟨i,h⟩ 0≠0) else false

theorem at_ (A:ZSquare (n+1)) (i:Fin (n+1)):pred_ A i=decide (A i 0≠0):=by simp [pred_,i.isLt]

theorem pick (A:ZSquare (n+1)) (i:Fin (n+1)):
    flag (pred_ A) i=decide (pivotRow A=some i):=by
  apply Bool.eq_iff_iff.mpr
  rw [first_,decide_eq_true_eq,at_]
  change (decide (A i 0≠0)=true ∧ _) ↔ (List.ofFn id).find? (fun r:Fin (n+1)=>decide (A r 0≠0))=some i
  rw [List.find?_ofFn_eq_some]
  simp only [id_eq]
  apply and_congr_right;intro _
  constructor
  · intro all
    refine ⟨i,rfl,?_⟩;intro r h
    have eq:=all r.val h
    rw [at_ A r] at eq
    rw [eq];decide
  · rintro ⟨i',eq,all⟩ t ht;subst i'
    let r:Fin (n+1):=⟨t,ht.trans i.isLt⟩
    have no:=all r ht
    rw [show pred_ A t=decide (A r 0≠0) from at_ A r]
    exact Bool.eq_false_iff.mpr no

theorem none_ (A:ZSquare (n+1)):seen (pred_ A) (n+1)=decide ((pivotRow A).isSome):=by
  cases eq:pivotRow A with
  | none=>
    have no:¬seen (pred_ A) (n+1)=true:=by
      intro h;obtain ⟨r,hr,bit⟩:=(exists_ ..).mp h
      have old:=no_row eq ⟨r,hr⟩
      simp [pred_,hr,old] at bit
    simpa using Bool.eq_false_iff.mpr no
  | some r=>
    have h:seen (pred_ A) (n+1)=true:=(exists_ ..).mpr ⟨r,r.isLt,by rw [at_];simp [some_row eq]⟩
    simpa using h

theorem cast_zero (k:ℕ) (z:ℤ) (bound:z.natAbs<2^k):
    ((z:Word (k+1))=0) ↔ z=0:=by
  constructor
  · intro cast
    have mag:=PermissionGaussianSignedWord.magnitude (k+1) z
    rw [cast,neg_zero,ite_self] at mag
    have v:=congrArg ZMod.val mag
    have fit:z.natAbs<2^(k+1):=bound.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))
    simp only [ZMod.val_zero,ZMod.val_natCast,Nat.mod_eq_of_lt fit] at v
    exact Int.natAbs_eq_zero.mp v.symm
  · rintro rfl;simp

theorem positive_word (k:ℕ) (z:ℤ) (bound:z.natAbs<2^k):
    decide (0<(z:Word (k+1)).val)=decide (z≠0):=by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Nat.pos_iff_ne_zero,ne_eq,ZMod.val_eq_zero,cast_zero k z bound]

#print axioms pick
#print axioms none_
#print axioms positive_word
end Paper7.PermissionGaussianPivotBits

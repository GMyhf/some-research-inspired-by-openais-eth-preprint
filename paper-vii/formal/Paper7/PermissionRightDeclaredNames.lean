import Paper7.AlgebraPermissionRightOldRows
import Paper7.AlgebraPermissionExposedCompactRank

/-! Move occurring names first in their original order and put every
declared but unused name after them. This is a permutation including
the fully empty instance and a never-used declared variable. -/
namespace Paper7.PermissionRightDeclaredNames
open DefinitionalCNF CNFCloning PermissionExposedCompactRank
open scoped Classical
theorem complement (b:ℕ→Bool) (n:ℕ):rank b n+rank (fun j=>!b j) n=n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [step,step];cases b n <;>simp only [Bool.not_true,Bool.not_false,Bool.toNat_true,Bool.toNat_false] <;>omega
def value (b:ℕ→Bool) (n i:ℕ):=if b i then rank b i else rank b n+rank (fun j=>!b j) i
theorem bound (b:ℕ→Bool) {i n:ℕ} (h:i<n):value b n i<n:=by
  cases h₁:b i
  · have lo:=ordered (fun j=>!b j) h (by simpa only [Bool.not_eq_true'] using h₁)
    simp only [value,h₁,Bool.false_eq_true,if_false];exact (Nat.add_lt_add_left lo _).trans_eq (complement b n)
  · have lo:=ordered b h h₁
    rw [value,h₁,if_pos rfl];exact lo.trans_le ((Nat.le_add_right ..).trans_eq (complement b n))
noncomputable def perm (b:ℕ→Bool) (n:ℕ):Equiv.Perm (Fin n):=
  let f:Fin n→Fin n:=fun i=>⟨value b n i.val,bound b i.isLt⟩
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨by
    intro a c h
    have eq:value b n a.val=value b n c.val:=congrArg Fin.val h
    cases av:b a.val <;>cases cv:b c.val
    · simp only [value,av,cv,Bool.false_eq_true,if_false,Nat.add_left_cancel_iff] at eq
      apply Fin.ext;rcases lt_trichotomy a.val c.val with lo|same|hi
      · exact False.elim ((ordered (fun j=>!b j) lo (by simpa only [Bool.not_eq_true'] using av)).ne eq)
      · exact same
      · exact False.elim ((ordered (fun j=>!b j) hi (by simpa only [Bool.not_eq_true'] using cv)).ne eq.symm)
    · simp only [value,av,cv,Bool.false_eq_true,if_false,if_true] at eq
      have lo:=ordered b c.isLt cv;omega
    · simp only [value,av,cv,Bool.false_eq_true,if_false,if_true] at eq
      have lo:=ordered b a.isLt av;omega
    · simp only [value,av,cv,if_true] at eq
      apply Fin.ext;rcases lt_trichotomy a.val c.val with lo|same|hi
      · exact False.elim ((ordered b lo av).ne eq)
      · exact same
      · exact False.elim ((ordered b hi cv).ne eq.symm),rfl⟩)
noncomputable def names (F:CNF (Fin n)):=perm (live F) n
theorem names_at (F:CNF (Fin n)) (e:Position F):((names F) (owner F e)).val=rank (live F) (owner F e).val:=by
  change value (live F) n (owner F e).val=_;simp only [value,(yes F _).mpr ⟨e,rfl⟩,if_true]
def tails (n:ℕ):CNF (Fin n):=List.ofFn (fun i:Fin n=>[(i,true),(i,false)])
noncomputable def target (F:CNF (Fin n)):=rename (names F) F++tails n
theorem all_hold (x:Fin n→Bool):Holds (tails n) x:=by
  intro C h;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h;cases e:x i
  all_goals simp [clauseValue,literalValue,e]
theorem valid (F:CNF (Fin n)) (x:Fin n→Bool):Holds (target F) x ↔ Holds F (x∘names F):=by
  rw [target,holds_append,holds_rename];exact and_iff_left (all_hold x)
noncomputable def models (F:CNF (Fin n)):{x//Holds (target F) x}≃{x//Holds F x}:=
  Equiv.subtypeEquiv ((names F).symm.arrowCongr (Equiv.refl Bool)) (fun x=>valid F x)
theorem count (F:CNF (Fin n)):Nat.card {x//Holds (target F) x}=Nat.card {x//Holds F x}:=Nat.card_congr (models F)
theorem length_ (F:CNF (Fin n)):(target F).length=F.length+n:=by simp [target,rename,tails]
theorem occupied (F:CNF (Fin n)):Function.Surjective (owner (target F)):=by
  intro i
  have mem:[(i,true),(i,false)]∈target F:=List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  obtain ⟨r,hr⟩:=List.mem_iff_get.mp mem
  have lit:(i,true)∈(target F)[r]:=by change _∈(target F).get r;rw [hr];simp
  obtain ⟨j,hj⟩:=List.mem_iff_get.mp lit
  exact ⟨⟨r,j⟩,congrArg Prod.fst hj⟩
theorem three (F:CNF (Fin n)) (wid:∀C∈F,C.length≤3):∀C∈target F,C.length≤3:=by
  intro C mem;rcases List.mem_append.mp mem with l|r
  · obtain ⟨D,h,rfl⟩:=List.mem_map.mp l;rw [List.length_map];exact wid D h
  · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp r;exact (by decide:2≤3)
#print axioms names_at
#print axioms count
#print axioms occupied
end Paper7.PermissionRightDeclaredNames


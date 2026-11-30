import Mathlib.Data.Nat.ModEq
import Paper7.AlgebraCanonicalTensor

/-! G4 one-way communication. Every effective input bit is queried by a
specific legal one-coordinate right operand. Binary protocol trees are
constructed and their actual leaf counts bound all one-way strategies. -/

namespace Paper7.DistributedBit

open scoped BigOperators

abbrev Words (r P : ℕ) := Fin r→Fin (2^P)
abbrev Effective {r : ℕ} (s : Fin r→ℕ) (j : ℕ) := (i : Fin r)→Fin (2^(j+1-s i))

def length {r : ℕ} (s : Fin r→ℕ) (j : ℕ) := ∑ i,(j+1-s i)
def count {r P : ℕ} (s : Fin r→ℕ) (u v : Words r P) : ℕ := ∑i,2^(s i)*(u i).val*(v i).val
def answer {r P : ℕ} (s : Fin r→ℕ) (j : ℕ) (u v : Words r P) := (count s u v).testBit j
def compact {r P : ℕ} (s : Fin r→ℕ) (j : ℕ) (u : Words r P) : Effective s j :=
  fun i => ⟨(u i).val%2^(j+1-s i),Nat.mod_lt _ (Nat.two_pow_pos _)⟩

def expand {r P j : ℕ} (s : Fin r→ℕ) (hj : j<P) (z : Effective s j) : Words r P :=
  fun i => ⟨(z i).val,lt_of_lt_of_le (z i).isLt (Nat.pow_le_pow_right (by decide) (by omega))⟩

@[simp] theorem compact_expand {r P j : ℕ} (s : Fin r→ℕ) (hj : j<P) (z : Effective s j) :
    compact s j (expand s hj z)=z := by funext i; apply Fin.ext; exact Nat.mod_eq_of_lt (z i).isLt

private theorem scale_mod (s t u : ℕ) : 2^s*(u%2^(t-s)) ≡ 2^s*u [MOD 2^t] := by
  have h := (Nat.mod_modEq u (2^(t-s))).mul_left' (2^s)
  apply h.of_dvd
  rw [←pow_add]
  exact pow_dvd_pow 2 (by omega)

private theorem sum_mod {I : Type*} (s : Finset I) (a b : I→ℕ) (m : ℕ) (h : ∀i∈s,a i ≡ b i [MOD m]) :
    (∑i∈s,a i) ≡ ∑i∈s,b i [MOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem compact_answer {r P j : ℕ} (s : Fin r→ℕ) (hj : j<P) (u v : Words r P) :
    answer s j (expand s hj (compact s j u)) v=answer s j u v := by
  have h : count s (expand s hj (compact s j u)) v ≡ count s u v [MOD 2^(j+1)] :=
    sum_mod Finset.univ _ _ _ (fun i _ => (scale_mod (s i) (j+1) (u i).val).mul_right (v i).val)
  have hh := congrArg (fun x : ℕ => x.testBit j) (show _%2^(j+1) = _%2^(j+1) from h)
  simpa only [Nat.testBit_mod_two_pow,decide_eq_true (Nat.lt_succ_self j),Bool.true_and] using hh

def probe {r P j : ℕ} (s : Fin r→ℕ) (hj : j<P) (i : Fin r) (k : ℕ) : Words r P :=
  fun a => if a=i then ⟨2^(j-s i-k),Nat.pow_lt_pow_right (by decide) (by omega)⟩ else 0

theorem probe_bit {r P j : ℕ} (s : Fin r→ℕ) (hj : j<P) (u : Words r P) (i : Fin r) (k : ℕ)
    (hk : k<j+1-s i) : answer s j u (probe s hj i k)=(u i).val.testBit k := by
  have hc : count s u (probe s hj i k)=2^(j-k)*(u i).val := by
    unfold count
    rw [Finset.sum_eq_single i]
    · change 2^(s i)*(u i).val*((if i=i then _ else _) : Fin (2^P)).val=_
      rw [if_pos rfl]
      change 2^(s i)*(u i).val*2^(j-s i-k)=_
      rw [Nat.mul_right_comm,←pow_add,show s i+(j-s i-k)=j-k by omega]
    · intro e _ he; simp [probe,he]
    · simp
  simp only [answer,hc,Nat.testBit_two_pow_mul,decide_eq_true (Nat.sub_le j k),Bool.true_and]
  rw [show j-(j-k)=k by omega]

theorem rows_iff {r P j : ℕ} (s : Fin r→ℕ) (hj : j<P) (u u' : Words r P) :
    (∀ v, answer s j u v=answer s j u' v) ↔ compact s j u=compact s j u' := by
  constructor
  · intro he; funext i; apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    change ((u i).val%2^(j+1-s i)).testBit k=((u' i).val%2^(j+1-s i)).testBit k
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases hk : k<j+1-s i
    · simp only [decide_eq_true hk,Bool.true_and]
      simpa only [probe_bit s hj _ i k hk] using he (probe s hj i k)
    · simp [hk]
  · intro he v
    rw [←compact_answer s hj u v,he,compact_answer]

theorem effective_card {r : ℕ} (s : Fin r→ℕ) (j : ℕ) : Fintype.card (Effective s j)=2^(length s j) := by
  simp only [Effective,Fintype.card_pi,Fintype.card_fin,Finset.prod_pow_eq_pow_sum,length]

inductive OneWay (X Y : Type*) where
  | leaf (answer : Y→Bool)
  | fork (ask : X→Bool) (zero one : OneWay X Y)

namespace OneWay
variable {X Y : Type*}

def depth : OneWay X Y → ℕ
  | .leaf _ => 0
  | .fork _ z o => max z.depth o.depth+1

def Leaves : OneWay X Y → Type
  | .leaf _ => Unit
  | .fork _ z o => z.Leaves ⊕ o.Leaves

noncomputable instance (t : OneWay X Y) : Fintype t.Leaves := by
  induction t with
  | leaf => exact inferInstanceAs (Fintype Unit)
  | fork _ z o iz io =>
    letI : Fintype z.Leaves := iz
    letI : Fintype o.Leaves := io
    exact inferInstanceAs (Fintype (z.Leaves ⊕ o.Leaves))

def path : (t : OneWay X Y)→X→t.Leaves
  | .leaf _, _ => ()
  | .fork a z o, x => if a x then Sum.inr (o.path x) else Sum.inl (z.path x)

def decode : (t : OneWay X Y)→t.Leaves→Y→Bool
  | .leaf f, _ => f
  | .fork _ z _, .inl l => z.decode l
  | .fork _ _ o, .inr l => o.decode l

def eval (t : OneWay X Y) (x : X) := t.decode (t.path x)

theorem leaves_le (t : OneWay X Y) : Nat.card t.Leaves≤2^t.depth := by
  induction t with
  | leaf => simp [Leaves,depth]
  | fork a z o iz io =>
    rw [depth,pow_succ]
    change Nat.card (z.Leaves ⊕ o.Leaves) ≤ _
    rw [Nat.card_sum]
    have hz := iz.trans (Nat.pow_le_pow_right (by decide : 0<2) (le_max_left z.depth o.depth))
    have ho := io.trans (Nat.pow_le_pow_right (by decide : 0<2) (le_max_right z.depth o.depth))
    omega

theorem fork_eval (a : X→Bool) (z o : OneWay X Y) (x : X) :
    (OneWay.fork a z o).eval x=if a x then o.eval x else z.eval x := by
  cases hh : a x <;> simp [eval,path,hh,decode]

def transmit : (n : ℕ)→(X→Fin n→Bool)→((Fin n→Bool)→Y→Bool)→OneWay X Y
  | 0, _, dec => .leaf (dec Fin.elim0)
  | n+1, enc, dec => .fork (fun x => enc x 0)
      (transmit n (fun x i => enc x i.succ) (fun t => dec (Fin.cons false t)))
      (transmit n (fun x i => enc x i.succ) (fun t => dec (Fin.cons true t)))

theorem transmit_depth (n : ℕ) (enc : X→Fin n→Bool) (dec : (Fin n→Bool)→Y→Bool) :
    (transmit n enc dec).depth=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [transmit,depth,ih,max_self]

theorem transmit_eval (n : ℕ) (enc : X→Fin n→Bool) (dec : (Fin n→Bool)→Y→Bool) (x : X) :
    (transmit n enc dec).eval x=dec (enc x) := by
  induction n with
  | zero =>
    change dec Fin.elim0=dec (enc x)
    exact congrArg dec (funext (fun i => i.elim0))
  | succ n ih =>
    rw [transmit,fork_eval]
    cases hh : enc x 0 with
    | false =>
      simp only [Bool.false_eq_true,if_false,ih]
      congr 1; funext i; cases i using Fin.cases <;> simp [hh]
    | true =>
      simp only [if_true,ih]
      congr 1; funext i; cases i using Fin.cases <;> simp [hh]
end OneWay

theorem one_way_optimum {r P j : ℕ} (s : Fin r→ℕ) (hj : j<P) :
    IsLeast {C | ∃ t : OneWay (Words r P) (Words r P), t.depth≤C ∧ (∀u v,t.eval u v=answer s j u v)}
      (length s j) := by
  classical
  let L := length s j
  let e : Effective s j ≃ (Fin L→Bool) := Fintype.equivOfCardEq (by rw [effective_card]; simp [L])
  constructor
  · let t : OneWay (Words r P) (Words r P) := OneWay.transmit L (fun u => e (compact s j u)) (fun m v => answer s j (expand s hj (e.symm m)) v)
    refine ⟨t,(OneWay.transmit_depth _ _ _).le,fun u v => ?_⟩
    change (OneWay.transmit L _ _).eval u v = _
    rw [OneWay.transmit_eval]
    simpa only [Equiv.symm_apply_apply] using compact_answer s hj u v
  · rintro C ⟨t,hd,hc⟩
    have inj : Function.Injective (fun z : Effective s j => t.path (expand s hj z)) := by
      intro z z' hz
      have hh := (rows_iff s hj (expand s hj z) (expand s hj z')).mp (fun v => by
        rw [←hc,←hc]; change t.decode _ v=t.decode _ v; exact congrArg (fun p => t.decode p v) hz)
      simpa using hh
    have h₁ := Nat.card_le_card_of_injective _ inj
    rw [Nat.card_eq_fintype_card,effective_card] at h₁
    have h₂ := (t.leaves_le).trans (Nat.pow_le_pow_right (by decide : 0<2) hd)
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (h₁.trans h₂)

#print axioms compact_answer
#print axioms probe_bit
#print axioms rows_iff
#print axioms OneWay.leaves_le
#print axioms one_way_optimum

end Paper7.DistributedBit

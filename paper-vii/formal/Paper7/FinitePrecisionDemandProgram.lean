import Paper7.FinitePrecisionEffective
import Paper7.FeatureOneHot

/-! A heterogeneous word DAG is traversed backwards, taking the maximum
of all fanout requests. Its actual numerical transitions are executed on
a common finite residue alphabet for the charged one-hot compiler. -/

namespace Paper7.EffectivePrecision

open FinitePrecision SharedCircuit TreeDescent FiniteArithmetic
open scoped BigOperators

variable {B R : Type}

inductive Gate (B : Type) (n : ℕ) where
  | constant (w z : ℕ)
  | input (w : ℕ) (i : B) (f : Bool→ℕ)
  | op (o : Op) (a b : Fin n)

def Gate.width {n : ℕ} : Gate B n→ℕ
  | .constant w _ | .input w _ _ => w
  | .op o _ _ => o.width

noncomputable def Gate.full (x : B→Bool) {n : ℕ} (g : Gate B n) (old : Fin n→ℕ) : ℕ :=
  match g with
  | .constant w z => trim w z
  | .input w i f => trim w (f (x i))
  | .op o a b => (o.table o.width (old a) (old b)).val

def Gate.ok {n : ℕ} (g : Gate B n) (old : Fin n→ℕ) : Prop :=
  match g with
  | .constant _ _ | .input _ _ _ => True
  | .op o a b => o.legal (old a) (old b)

noncomputable def Legal (x : B→Bool) : {n : ℕ}→Program (Gate B) n→Prop
  | _, .empty => True
  | _, .push p g => Legal x p ∧ g.ok (p.run (Gate.full x))

def Gate.request {n : ℕ} (g : Gate B n) (h : ℕ) (i : Fin n) : ℕ :=
  match g with
  | .constant _ _ | .input _ _ _ => 0
  | .op o a b => max (if i=a then (o.inputs h).1 else 0) (if i=b then (o.inputs h).2 else 0)

def previous {n : ℕ} (g : Gate B n) (q : Fin (n+1)→ℕ) (i : Fin n) := max (q i.succ) (g.request (q 0) i)

def InRange : {n : ℕ}→Program (Gate B) n→(Fin n→ℕ)→Prop
  | _, .empty, _ => True
  | _, .push p g, q => q 0≤g.width ∧ InRange p (previous g q)

def peak : {n : ℕ}→Program (Gate B) n→(Fin n→ℕ)→ℕ
  | _, .empty, _ => 0
  | _, .push p g, q => max (q 0) (peak p (previous g q))

def embed (H h n : ℕ) : Word H := (trim h n : ℕ)

theorem embed_val {h H : ℕ} (hh : h≤H) (n : ℕ) : (embed H h n).val=trim h n := by
  rw [embed,ZMod.val_natCast,Nat.mod_eq_of_lt]
  exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos h)) (Nat.pow_le_pow_right (by decide) hh)

noncomputable def Gate.small (H h : ℕ) {n : ℕ} : Gate B n→FeatureOneHot.Gate B (Word H) n
  | .constant w z => .constant (embed H h (trim w z))
  | .input w i f => .input i (fun b=>embed H h (trim w (f b)))
  | .op o a b => .binary a b (fun v s=>(o.table h v.val s.val).val)

noncomputable def compress (H : ℕ) : {n : ℕ}→Program (Gate B) n→(Fin n→ℕ)→
    Program (FeatureOneHot.Gate B (Word H)) n
  | _, .empty, _ => .empty
  | _, .push p g, q => .push (compress H p (previous g q)) (g.small H (q 0))

theorem trim_weaken {h k x y : ℕ} (hk : h≤k) (he : trim k x=trim k y) : trim h x=trim h y := by
  rw [←trim_trim hk x,←trim_trim hk y,he]

private theorem table_values {h : ℕ} (o : Op) (hh : h≤o.width) (u v x y : ℕ) (ok : o.legal x y)
    (hx : trim (o.inputs h).1 u=trim (o.inputs h).1 x)
    (hy : trim (o.inputs h).2 v=trim (o.inputs h).2 y) :
    (o.table h u v).val=trim h (o.table o.width x y).val := by
  have ht : o.table h u v=narrow hh (o.table o.width x y) := by
    rw [o.adequate hh x y ok,←hx,←hy,o.table_trim]
  rw [ht,narrow_val,ZMod.val_natCast];rfl

theorem compressed_values {n : ℕ} (p : Program (Gate B) n) (x : B→Bool) (q : Fin n→ℕ)
    (H : ℕ) (cap : peak p q≤H) (range : InRange p q) (ok : Legal x p) (i : Fin n) :
    trim (q i) (((compress H p q).run (FeatureOneHot.Gate.value x) i).val)=
      trim (q i) (p.run (Gate.full x) i) := by
  induction p with
  | empty => exact i.elim0
  | push p g ih =>
    have h0 : q 0≤H := (le_max_left _ _).trans cap
    have hp : peak p (previous g q)≤H := (le_max_right _ _).trans cap
    have old (j) := ih (previous g q) hp range.2 ok.1 j
    refine Fin.cases ?_ (fun j=>trim_weaken (le_max_left (q j.succ) _) (old j)) i
    change trim (q 0) (FeatureOneHot.Gate.value x (g.small H (q 0))
        ((compress H p (previous g q)).run (FeatureOneHot.Gate.value x))).val=
      trim (q 0) (g.full x (p.run (Gate.full x)))
    cases g with
    | constant w z => simp [Gate.small,FeatureOneHot.Gate.value,Gate.full,embed_val h0,trim_trim le_rfl]
    | input w j f => simp [Gate.small,FeatureOneHot.Gate.value,Gate.full,embed_val h0,trim_trim le_rfl]
    | op o a b =>
      let V := (compress H p (previous (B:=B) (.op o a b) q)).run (FeatureOneHot.Gate.value x)
      let F := p.run (Gate.full x)
      have ha : (o.inputs (q 0)).1≤previous (B:=B) (Gate.op o a b) q a := by
        simp [previous,Gate.request]
      have hb : (o.inputs (q 0)).2≤previous (B:=B) (Gate.op o a b) q b := by
        simp [previous,Gate.request]
      have hv := table_values o range.1 (V a).val (V b).val (F a) (F b) ok.2
        (trim_weaken ha (old a)) (trim_weaken hb (old b))
      let z := (o.table (q 0) (V a).val (V b).val)
      change trim (q 0) ((z.val : Word H).val)=_
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt (lt_of_lt_of_le z.val_lt (Nat.pow_le_pow_right (by decide) h0))]
      rw [show trim (q 0) z.val=z.val from Nat.mod_eq_of_lt z.val_lt]
      exact hv

/-- Weighted formal output, including the padding of different demanded
widths into one actual alphabet of exactly 2^H states. -/
theorem weighted_compressed [Fintype B] [DecidableEq B] [CommSemiring R] {n : ℕ}
    (p : Program (Gate B) n) (out : Fin n) (q : Fin n→ℕ) (range : InRange p q)
    (ok : ∀x,Legal x p) (decode : ℕ→R) :
    let H := peak p q
    let t := compress H p q
    let dec := fun z : Word H=>decode (trim (q out) z.val)
    ∃ c : Circuit R (B×Bool) Unit,
      c.gates≤16*(n+2)*(Fintype.card B+1)*(2^H+1)^2*
        2^(FeatureContexts.width (FeatureProgram.erase (FeatureOneHot.decodeProgram t out dec))) ∧
      evaluate (circuitMap (MvPolynomial.C : R→+*MvPolynomial (B×Bool) R) c) MvPolynomial.X ()=
        ∑x : B→Bool,(∏i,MvPolynomial.X (i,x i))*MvPolynomial.C (decode (trim (q out) (p.run (Gate.full x) out))) := by
  let H := peak p q
  let t := compress H p q
  let dec (z : Word H) := decode (trim (q out) z.val)
  obtain ⟨c,hc,he⟩ := FeatureOneHot.finite_state_compiler t out dec
  refine ⟨c,by simpa [state_card] using hc,he.trans ?_⟩
  apply Finset.sum_congr rfl
  intro x _
  rw [show dec (t.run (FeatureOneHot.Gate.value x) out)=decode (trim (q out) (p.run (Gate.full x) out)) from
    congrArg decode (compressed_values p x q H le_rfl range (ok x) out)]

#print axioms compressed_values
#print axioms weighted_compressed

end Paper7.EffectivePrecision

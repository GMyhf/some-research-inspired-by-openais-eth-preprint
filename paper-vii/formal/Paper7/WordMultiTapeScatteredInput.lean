import Paper7.WordMultiTapeTableauBinary

/-! Fixed affine byte lanes gather their bits from one immutable raw
binary input. They are formulas for actual initial media, not supplied
computation traces or assumed populated work tapes. -/
namespace Paper7.WordSimulation.MultiTape.ScatteredInput
open BooleanTree CounterCode.Stmt.Emitter UniformTableau

structure Field (A : Type) where
  base : A
  length : A
  stride : ℕ
  offset : ℕ

def Field.values (f : Field (Term d)) (v : Fin d→ℕ) : Field ℕ:=
  ⟨f.base.eval v,f.length.eval v,f.stride,f.offset⟩
def Field.up (f : Field (Term d)) : Field (Term (d+1)):=⟨f.base.up,f.length.up,f.stride,f.offset⟩
def Field.index (f : Field ℕ) (i : ℕ):=f.base+f.stride*i+f.offset
def Field.read (f : Field ℕ) (raw : ℤ→Bool) (z : ℤ):=
  if 0≤z ∧ z<(f.length:ℤ) then raw (f.index z.toNat) else false
def Field.valid (f : Field ℕ) (N : ℕ):=∀i<f.length,f.index i<N

def Field.expression (f : Field (Term d)) (T pos : Term d) : Formula d:=
  interval T f.length pos (.bit ((f.base.plus ((Term.constant f.stride).times (pos.minus T))).plus (.constant f.offset)))

theorem field_value (f : Field (Term d)) (T pos : Term d) (v : Fin d→ℕ) (raw : ℤ→Bool) :
    (f.expression T pos).value v raw=(f.values v).read raw (-(T.eval v:ℤ)+(pos.eval v:ℤ)):=by
  rw [Field.expression,interval_value]
  unfold Field.read
  have eq : T.eval v≤pos.eval v ∧ pos.eval v<T.eval v+f.length.eval v ↔
      0≤ -(T.eval v:ℤ)+(pos.eval v:ℤ) ∧ -(T.eval v:ℤ)+(pos.eval v:ℤ)<((f.values v).length:ℤ):=by
    change _ ↔ 0≤ -(T.eval v:ℤ)+(pos.eval v:ℤ) ∧ -(T.eval v:ℤ)+(pos.eval v:ℤ)<(f.length.eval v:ℤ)
    omega
  by_cases h:T.eval v≤pos.eval v ∧ pos.eval v<T.eval v+f.length.eval v
  · rw [if_pos h,if_pos (eq.mp h)]
    simp only [bit_value,Field.index,Field.values,Term.plus,Term.minus,Term.eval,Bin.eval,Term.times_value]
    have number : (-(T.eval v:ℤ)+(pos.eval v:ℤ)).toNat=pos.eval v-T.eval v:=by omega
    rw [number]
  · rw [if_neg h,if_neg (fun bad=>h (eq.mpr bad))]

theorem field_safe (f : Field (Term d)) (T pos : Term d) (v : Fin d→ℕ) (N : ℕ)
    (bounded : (f.values v).valid N) : (f.expression T pos).safe v N:=by
  simp only [Field.expression,interval,Formula.safe,Formula.tree,Term.minus,Term.plus,Term.eval,
    Bin.eval,Nat.sub_eq_zero_iff_le,Term.times_value]
  split
  next lower=>
    split
    next upper=>
      change f.base.eval v+f.stride*(pos.eval v-T.eval v)+f.offset<N
      exact bounded _ (by change pos.eval v-T.eval v<f.length.eval v;omega)
    next h=>trivial
  next h=>trivial

def media (fields : Fin k→Fin B→Option (Field ℕ)) (raw : ℤ→Bool) (i : Fin k) (z : ℤ) (h : Fin B):=
  ((fields i h).map (fun f=>f.read raw z)).getD false

def state (control : Fin q→Bool) (fields : Fin k→Fin B→Option (Field ℕ)) (raw : ℤ→Bool) : Config q k B:=
  ⟨control,fun _=>0,media fields raw⟩

def lane (fields : Fin k→Fin B→Option (Field (Term d))) (T pos : Term d) : Lane k B→Formula d
  | .inl _=>.branch pos T (.fixed true) (.fixed false)
  | .inr (i,h)=>((fields i h).map (fun f=>f.expression T pos)).getD (.fixed false)

def evaluated (fields : Fin k→Fin B→Option (Field (Term d))) (v : Fin d→ℕ):=
  fun i h=>(fields i h).map (fun f=>f.values v)

theorem lane_value (control : Fin q→Bool) (fields : Fin k→Fin B→Option (Field (Term d)))
    (T pos : Term d) (v : Fin d→ℕ) (raw : ℤ→Bool) (W : ℕ) (i : Fin W) (at_ : pos.eval v=i.val)
    (l : Lane k B) :
    (lane fields T pos l).value v raw=
      pin (-(T.eval v:ℤ)) (state control (evaluated fields v) raw) (.inr (l,i)):=by
  rcases l with j|⟨j,h⟩
  · rw [lane,branch_value,at_]
    change (if i.val=T.eval v then true else false)=decide (0= -(T.eval v:ℤ)+(i.val:ℤ))
    split_ifs <;> simp_all;omega
  · unfold lane
    cases eq:fields j h with
    | none=>simp [eq,pin,state,media,evaluated,Formula.value,Formula.tree,Expr.value]
    | some f=>
      simpa only [eq,Option.map_some,Option.getD_some,pin,state,media,evaluated,at_,position] using
        field_value f T pos v raw

theorem lane_safe (fields : Fin k→Fin B→Option (Field (Term d))) (T pos : Term d)
    (v : Fin d→ℕ) (N : ℕ)
    (bounded : ∀i h f,fields i h=some f→(f.values v).valid N) (l : Lane k B) :
    (lane fields T pos l).safe v N:=by
  rcases l with j|⟨j,h⟩
  · exact branch_safe _ _ _ _ _ _ trivial trivial
  · simp only [lane]
    cases eq:fields j h with
    | none=>trivial
    | some f=>exact field_safe f T pos v N (bounded j h f eq)

#print axioms lane_value
end Paper7.WordSimulation.MultiTape.ScatteredInput

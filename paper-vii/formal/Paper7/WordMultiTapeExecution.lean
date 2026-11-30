import Paper7.WordMultiTapeWindow

/-! Finite ordinary inputs, initial heads and blank cells, full clocked
execution, and the relation between the finite tableau and the unbounded
two-sided source tapes. -/
namespace Paper7.WordSimulation.MultiTape
variable {m u q k B N : ℕ}

abbrev Seed (m : ℕ) := Fin m ⊕ Bool

def seedValue (x : Fin m→Bool) (s : Seed m) : Bool := Sum.elim x id s

structure Start (m u q k B : ℕ) where
  register : Fin q→Bool
  blank : Fin B→Bool
  cell : Fin k→Fin u→Fin B→Seed m

def initialCell (S : Start m u q k B) (j : Fin k) (z : ℤ) (h : Fin B) : Seed m :=
  if z<0 then .inr (S.blank h) else if hi : z.toNat<u then S.cell j ⟨z.toNat,hi⟩ h else .inr (S.blank h)

def initial (S : Start m u q k B) (x : Fin m→Bool) : Config q k B :=
  ⟨S.register,fun _=>0,fun j z h=>seedValue x (initialCell S j z h)⟩

def initialRef (S : Start m u q k B) (o : ℤ) : Window q k B N→Seed m
  | .inl i => .inr (S.register i)
  | .inr (.inl (_,i)) => .inr (decide (0=position o i))
  | .inr (.inr ((j,i),h)) => initialCell S j (position o i) h

def initBlock (S : Start m u q k B) (o : ℤ) (N : ℕ) : Block (Fin m) (Window q k B N) :=
  (Block.fork (.wire id) (Block.fork (.constant false) (.constant true))).project (fun i=>
    match initialRef S o i with
    | .inl j => .inl j
    | .inr b => .inr (if b then .inr () else .inl ()))

theorem init_value (S : Start m u q k B) (o : ℤ) (x : Fin m→Bool) :
    (initBlock S o N).run x=pins o (initial S x) := by
  have ref (z : Window q k B N) : (initBlock S o N).run x z=seedValue x (initialRef S o z) := by
    cases val : initialRef S o z with
    | inl j => simp [initBlock,val,Block.run,seedValue]
    | inr b => cases b <;> simp [initBlock,val,Block.run,seedValue]
  funext z
  rw [ref]
  rcases z with i|⟨j,i⟩|⟨⟨j,i⟩,h⟩ <;> rfl

def windowSize (u T : ℕ) := 2*T+u+1

theorem window_visible (M : Machine q k B) (S : Start m u q k B) (x : Fin m→Bool) (t T : ℕ) (le : t≤T) :
    Visible (-(T:ℤ)) (windowSize u T) (run M (initial S x) t) := by
  intro j
  let z := (run M (initial S x) t).head j
  have H := reach M (initial S x) t j
  change 0-(t:ℤ)≤z ∧ z≤0+(t:ℤ) at H
  have pos : 0≤z+(T:ℤ) := by omega
  have castEq : (((z+(T:ℤ)).toNat : ℕ) : ℤ)=z+(T:ℤ) := Int.toNat_of_nonneg pos
  have idx : (z+(T:ℤ)).toNat<windowSize u T := by unfold windowSize; omega
  refine ⟨⟨_,idx⟩,?_⟩
  change z= -(T:ℤ)+(((z+(T:ℤ)).toNat : ℕ) : ℤ)
  omega

def clocks (M : Machine q k B) (N : ℕ) : ℕ→Block (Window q k B N) (Window q k B N)
  | 0 => .wire id
  | t+1 => .seq (clocks M N t) (stepBlock M N)

theorem clocks_price (M : Machine q k B) (N t : ℕ) : (clocks M N t).gates=t*(stepBlock M N).gates := by
  induction t with
  | zero => simp [clocks,Block.gates]
  | succ t ih => simp [clocks,Block.gates,ih,Nat.succ_mul]

theorem clocks_value (M : Machine q k B) (C : Config q k B) (o : ℤ) (t : ℕ)
    (vis : ∀ s,s<t→Visible o N (run M C s)) :
    (clocks M N t).run (pins o C)=pins o (run M C t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (stepBlock M N).run ((clocks M N t).run (pins o C))=_
    rw [ih (fun s h=>vis s (Nat.lt_succ_of_lt h))]
    exact step_value _ _ _ (vis t (Nat.lt_succ_self t))

def tableau (M : Machine q k B) (S : Start m u q k B) (T : ℕ) :=
  (initBlock S (-(T:ℤ)) (windowSize u T)).seq (clocks M (windowSize u T) T)

theorem tableau_value (M : Machine q k B) (S : Start m u q k B) (T : ℕ) (x : Fin m→Bool) :
    (tableau M S T).run x=pins (-(T:ℤ)) (run M (initial S x) T) := by
  change (clocks _ _ _).run ((initBlock _ _ _).run _)=_
  rw [init_value]
  exact clocks_value _ _ _ _ (fun s h=>window_visible M S x s T h.le)

theorem tableau_price (M : Machine q k B) (S : Start m u q k B) (T : ℕ) :
    (tableau M S T).gates≤2+T*stepPrice q k B (windowSize u T) := by
  change 2+(clocks _ _ _).gates≤_
  rw [clocks_price]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left T (step_price ..)) _

end Paper7.WordSimulation.MultiTape
#print axioms Paper7.WordSimulation.MultiTape.window_visible
#print axioms Paper7.WordSimulation.MultiTape.tableau_value
#print axioms Paper7.WordSimulation.MultiTape.tableau_price

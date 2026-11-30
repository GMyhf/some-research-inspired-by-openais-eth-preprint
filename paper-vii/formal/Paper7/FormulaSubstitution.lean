import Paper7.BalancedProduct

namespace Paper7.FormulaSubstitution

open TreeDescent HomogeneousCompilation BalancedProduct

variable {R S I J : Type}

def replace (f : I → Expr R J) : Expr R I → Expr R J
  | .atom (.inl i) => f i
  | .atom (.inr r) => .atom (.inr r)
  | .binary op a b => .binary op (replace f a) (replace f b)

theorem value [CommRing R] [CommRing S] (f : I → Expr R J) (e : Expr R I)
    (q : R →+* S) (x : J → S) :
    (replace f e).evalMap q x=e.evalMap q (fun i => (f i).evalMap q x) := by
  induction e with
  | atom w => cases w <;> rfl
  | binary op a b ha hb => simp only [replace,Expr.evalMap,ha,hb]

theorem cost (f : I → Expr R J) (e : Expr R I) (B : ℕ) (hf : ∀ i,(f i).ops≤B) :
    (replace f e).ops+1≤(e.ops+1)*(B+1) := by
  induction e with
  | atom w =>
    cases w with
    | inl i => simpa [replace,Expr.ops] using Nat.add_le_add_right (hf i) 1
    | inr r => simp [replace,Expr.ops]
  | binary op a b ha hb =>
    simp only [replace,Expr.ops]
    nlinarith

theorem depth_bound (f : I → Expr R J) (e : Expr R I) (D : ℕ) (hf : ∀ i,depth (f i)≤D) :
    depth (replace f e)≤depth e+D := by
  induction e with
  | atom w => cases w with
    | inl i => simpa only [replace,depth,Nat.zero_add] using hf i
    | inr r => exact Nat.zero_le _
  | binary op a b ha hb => simp only [replace,depth]; omega

def wire (w : I → Wire R J) : I → Expr R J := fun i => .atom (w i)

theorem wire_cost (w : I → Wire R J) (e : Expr R I) : (replace (wire w) e).ops=e.ops := by
  induction e with
  | atom a => cases a <;> rfl
  | binary op a b ha hb => simp [replace,Expr.ops,ha,hb]

theorem wire_depth (w : I → Wire R J) (e : Expr R I) : depth (replace (wire w) e)=depth e := by
  induction e with
  | atom a => cases a <;> rfl
  | binary op a b ha hb => simp [replace,depth,ha,hb]

#print axioms value
#print axioms cost
#print axioms depth_bound
#print axioms wire_cost

end Paper7.FormulaSubstitution

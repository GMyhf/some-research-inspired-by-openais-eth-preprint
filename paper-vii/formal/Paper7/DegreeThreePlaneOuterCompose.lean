import Paper7.DegreeThreePlaneOuterPaths

/-! A translated or concatenated route retains every original segment.
The common point of a concatenation becomes one private bend. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Corridor.Path
variable {X Y:Type} {R:X→X→Prop} {temp:X→Prop} {S:Y→Y→Prop} {soft:Y→Prop} {a b c:X}

def one (e:R a b):Path R temp a b where
  length:=1
  positive:=by decide
  point i:=if i=0 then a else b
  head:=rfl
  tail:=rfl
  step:=by
    intro i h
    have eq:i=0:=by omega
    subst i;exact e
  interior:=by intro i h k;omega

def map (f:X→Y) (P:Path R temp a b) (edges:∀u v,R u v→S (f u) (f v)) (private_:∀u,temp u→soft (f u)):
    Path S soft (f a) (f b) where
  length:=P.length
  positive:=P.positive
  point i:=f (P.point i)
  head:=congrArg f P.head
  tail:=congrArg f P.tail
  step i h:=edges _ _ (P.step i h)
  interior i lo hi:=private_ _ (P.interior i lo hi)

def append (P:Path R temp a b) (Q:Path R temp b c) (joint:temp b):Path R temp a c where
  length:=P.length+Q.length
  positive:=by have:=P.positive;omega
  point i:=if i≤P.length then P.point i else Q.point (i-P.length)
  head:=by rw [if_pos (Nat.zero_le _)];exact P.head
  tail:=by
    have boot:=Q.positive
    rw [if_neg (by omega),Nat.add_sub_cancel_left];exact Q.tail
  step:=by
    intro i h
    by_cases hi:i<P.length
    · rw [if_pos hi.le,if_pos (by omega)];exact P.step i hi
    · by_cases eq:i=P.length
      · rw [eq,if_pos (le_refl _),if_neg (by omega),Nat.add_sub_cancel_left,P.tail]
        have step₀:=Q.step 0 Q.positive
        rw [Q.head] at step₀;exact step₀
      · rw [if_neg (by omega),if_neg (by omega)]
        have next_:i+1-P.length=i-P.length+1:=by omega
        rw [next_];exact Q.step _ (by omega)
  interior:=by
    intro i lo hi
    by_cases h:i≤P.length
    · rw [if_pos h]
      rcases h.lt_or_eq with lt_|rfl
      · exact P.interior i lo lt_
      · exact P.tail.symm ▸ joint
    · rw [if_neg h];exact Q.interior _ (by omega) (by omega)
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Corridor.Path
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Corridor.Path.append

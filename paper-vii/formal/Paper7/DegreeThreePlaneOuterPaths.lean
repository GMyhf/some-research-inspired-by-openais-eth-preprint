import Paper7.DegreeThreePlaneOuterTrace

/-! On a subdivided directed graph, new vertices have at most one
predecessor and one successor. A meeting at such a vertex determines
both original endpoints and the index of the meeting along each path. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Corridor
variable {X:Type} {R:X → X → Prop} {temp:X → Prop} {a b c d:X}
structure Path (R:X → X → Prop) (temp:X → Prop) (a b:X) where
  length:ℕ
  positive:0<length
  point:ℕ → X
  head:point 0=a
  tail:point length=b
  step:∀i<length,R (point i) (point (i+1))
  interior:∀i,0 < i → i<length → temp (point i)

abbrev Incoming (R:X → X → Prop) (temp:X → Prop):Prop:=∀u,temp u → ∀v w,R v u → R w u → v=w
abbrev Outgoing (R:X → X → Prop) (temp:X → Prop):Prop:=Incoming (fun x y=>R y x) temp

namespace Path

def reverse (P:Path R temp a b):Path (fun x y=>R y x) temp b a where
  length:=P.length
  positive:=P.positive
  point i:=P.point (P.length-i)
  head:=by simpa only [Nat.sub_zero] using P.tail
  tail:=by simpa only [Nat.sub_self] using P.head
  step:=by
    intro i h
    have change_:P.length-(i+1)+1=P.length-i:=by omega
    have h':P.length-(i+1)<P.length:=by omega
    exact change_ ▸ P.step _ h'
  interior:=by intro i h k;exact P.interior _ (by omega) (by omega)

theorem back (pin:Incoming R temp) (P:Path R temp a b) (Q:Path R temp c d) (pa:¬temp a) (pc:¬temp c)
    {i j:ℕ} (hi:i<P.length) (hj:j<Q.length) (eq:P.point i=Q.point j):i=j ∧ a=c:=by
  induction i generalizing j with
  | zero=>
    cases j with
    | zero=>exact ⟨rfl,P.head.symm.trans (eq.trans Q.head)⟩
    | succ j=>exact False.elim (pa (P.head ▸ eq.symm ▸ Q.interior _ (by omega) hj))
  | succ i ih=>
    cases j with
    | zero=>exact False.elim (pc (Q.head ▸ eq ▸ P.interior _ (by omega) hi))
    | succ j=>
      have pre:=pin _ (P.interior _ (by omega) hi) _ _ (P.step i (by omega)) (eq.symm ▸ Q.step j (by omega))
      obtain ⟨ij,h⟩:=ih (by omega) (by omega) pre
      exact ⟨congrArg Nat.succ ij,h⟩

theorem meeting (pin:Incoming R temp) (pout:Outgoing R temp) (P:Path R temp a b) (Q:Path R temp c d)
    (pa:¬temp a) (pb:¬temp b) (pc:¬temp c) (pd:¬temp d) {i j:ℕ}
    (vi:0 < i) (hi:i<P.length) (vj:0 < j) (hj:j<Q.length) (eq:P.point i=Q.point j):a=c ∧ b=d ∧ i=j:=by
  obtain ⟨eqi,left⟩:=back pin P Q pa pc hi hj eq
  have rev_eq:P.reverse.point (P.length-i)=Q.reverse.point (Q.length-j):=by
    change P.point (P.length-(P.length-i))=Q.point (Q.length-(Q.length-j))
    have u:P.length-(P.length-i)=i:=by omega
    have v:Q.length-(Q.length-j)=j:=by omega
    simpa only [u,v] using eq
  have right:=back pout P.reverse Q.reverse pb pd (Nat.sub_lt P.positive vi) (Nat.sub_lt Q.positive vj) rev_eq
  exact ⟨left,right.2,eqi⟩

end Path
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Corridor
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Corridor.Path.meeting

import Paper7.NativeMersenneCECollision

/-! Read the actual printer's earlier labels in the matching. The step
trial never examines the literal pins. Its only previously assigned
right labels belong to edges with smaller original indices. -/
noncomputable section
namespace Paper7.NativeMersenne.GraphFirst
open NativeGraphLabels NativePhysicalSlots.Packing MainConditional NativeGraphCounter
open scoped BigOperators

def leftLabel (a:ℕ) (i:Fin E):Words a:=finalWord (id:Fin E→Fin E) id (.inl i)
def rightLabel (a:ℕ) (i:Fin E):Words a:=finalWord (id:Fin E→Fin E) id (.inr i)

def stage (E a t:ℕ) (c:Words a):Frame a E:=
  trial (state (id:Fin E→Fin E) id a t) t (finFunctionFinEquiv c).val

theorem at_key (c:Words a) (j:Fin E⊕Fin E) (t:ℕ):
    stage E a t c j=if key j=t then some c else
      if key j<t then some (finalWord (id:Fin E→Fin E) id j) else none:=by
  change (if key j=t then some (code a (finFunctionFinEquiv c).val) else _)=_
  rw [decode]
  by_cases h:key j=t
  · simp only [if_pos h]
  · simp only [if_neg h];by_cases old:key j<t
    · rw [if_pos old];exact preserved id id t j old
    · rw [if_neg old];exact blank id id t j (by omega)

theorem left_stage (j i:Fin E) (c:Words a):
    stage E a j.val c (.inl i)=(if i=j then some c else if i.val<j.val then some (leftLabel a i) else none) ∧
    stage E a j.val c (.inr i)=none:=by
  rw [at_key,at_key,key_left,key_right]
  have eq_:i.val=j.val↔i=j:=Fin.ext_iff.symm
  have lt:=j.isLt
  simp only [eq_,if_neg (by omega:E+i.val≠j.val),if_neg (by omega:¬E+i.val<j.val)]
  exact ⟨rfl,trivial⟩

theorem right_stage (j i:Fin E) (c:Words a):
    stage E a (E+j.val) c (.inl i)=some (leftLabel a i) ∧
    stage E a (E+j.val) c (.inr i)=
      (if i=j then some c else if i.val<j.val then some (rightLabel a i) else none):=by
  rw [at_key,at_key,key_left,key_right]
  have h:i.val<E+j.val:=by have:=i.isLt;omega
  have eq_:E+i.val=E+j.val ↔ i=j:=by rw [Nat.add_right_inj,Fin.ext_iff]
  simp only [if_neg h.ne,if_pos h,eq_,Nat.add_lt_add_iff_left]
  exact ⟨rfl,rfl⟩

theorem minimum_score (i:Fin E⊕Fin E) (c:Words a):
    score id id (stage E a (key i) (finalWord id (id:Fin E→Fin E) i))≤score id id (stage E a (key i) c):=by
  let t:=key i;let p:=state (id:Fin E→Fin E) id a t
  let w:=pickWord (id:Fin E→Fin E) id p t
  have same:(finFunctionFinEquiv (finalWord (a:=a) (id:Fin E→Fin E) id i)).val=w.val:=by
    change (finFunctionFinEquiv (code a w.val)).val=w.val
    rw [code,Equiv.apply_symm_apply];exact Nat.mod_eq_of_lt w.isLt
  change prices id id p t (finFunctionFinEquiv (finalWord (a:=a) (id:Fin E→Fin E) id i)).val≤prices id id p t (finFunctionFinEquiv c).val
  rw [same]
  exact le_of_not_gt (fun h=>best (prices id id p t) (show 0<W a by unfold W;positivity) _ (finFunctionFinEquiv c).isLt (Or.inl h))

theorem left_minimum (j:Fin E) (c:Words a):
    score id id (stage E a j.val (leftLabel a j))≤score id id (stage E a j.val c):=minimum_score (.inl j) c

theorem right_minimum (j:Fin E) (c:Words a):
    score id id (stage E a (E+j.val) (rightLabel a j))≤score id id (stage E a (E+j.val) c):=minimum_score (.inr j) c

end Paper7.NativeMersenne.GraphFirst
#print axioms Paper7.NativeMersenne.GraphFirst.left_minimum
#print axioms Paper7.NativeMersenne.GraphFirst.right_minimum

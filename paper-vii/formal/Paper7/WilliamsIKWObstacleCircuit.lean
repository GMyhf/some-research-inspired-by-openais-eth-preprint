import Paper7.WilliamsIKWFiberCircuit

noncomputable section
namespace Paper7.WilliamsIKW.NW
open Finset CircuitEncoding Boards Fiber Sampling
variable {m n Q k:ℕ} [Fact Q.Prime] {S:Shape} {T:Type} [DecidableEq T]
abbrev Round (S:Shape) (n:ℕ):=Fin (S.rounds.at_ n)
def responses (rows:Round S n→Fin m→T) (H:(Fin m→ZMod Q)→ZMod Q)
    (z:Seed (Fin m) T (ZMod Q)):Challenges S n Q:=fun i=>fin (H (project (rows i) z))
def common (a b:Fin m→T):Finset (Fin m):=Finset.univ.filter (fun j=>a j=b j)
omit [Fact Q.Prime] in
theorem same_other (a b:Fin m→T) (z:Seed (Fin m) T (ZMod Q)) (u v:Fin m→ZMod Q)
    (same:∀j∈common a b,u j=v j):
    project b (overwrite a z u)=project b (overwrite a z v):=by
  funext j;by_cases h:b j=a j
  · simp only [project,overwrite,h];exact same j (mem_filter.mpr ⟨mem_univ _,h.symm⟩)
  · simp [project,overwrite,h]
def primary {I:Type} (i:I):Circuit I:=⟨0,.empty,.inl i⟩
theorem per_wire (rows:Round S n→Fin m→T) (H:(Fin m→ZMod Q)→ZMod Q) (i:Round S n)
    (z:Seed (Fin m) T (ZMod Q)) (thin:∀j:Round S n,(j.val < i.val) → (common (rows i) (rows j)).card≤k)
    (l:Fin (span i.val Q)):∃C:Circuit (Fin (Width m Q)),C.gates≤11*2^(k*bits Q) ∧
      ∀u y,C.eval (payload u y)=query i (responses rows H (overwrite (rows i) z u)) (fin y) l:=by
  let a:=l.val/bits Q
  let b:Fin (bits Q):=⟨l.val%bits Q,Nat.mod_lt _ (Nat.succ_pos _)⟩
  by_cases before:a < i.val
  · let j:Round S n:=⟨a,before.trans i.isLt⟩
    let f:=fun u:Fin m→ZMod Q=>FiniteThreshold.digits (bits Q) (H (project (rows j) (overwrite (rows i) z u))).val b
    obtain ⟨C,fee,reads⟩:=sparse (common (rows i) (rows j)) f (fun u v h=>
      congrArg (fun w=>FiniteThreshold.digits (bits Q) (H w).val b) (same_other _ _ z u v h))
    refine ⟨C,fee.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_right _ (thin j before)))),?_⟩
    intro u y;rw [reads];dsimp only [a] at before;unfold query;dsimp only;rw [dif_pos before];rfl
  · refine ⟨primary (proposed m b),Nat.zero_le _,?_⟩;intro u y
    change payload u y (proposed m b)=_
    rw [payload_last];dsimp only [a] at before;unfold query;dsimp only;rw [dif_neg before];rfl
theorem obstruction_circuit (rows:Round S n→Fin m→T) (H:(Fin m→ZMod Q)→ZMod Q)
    (i:Round S n) (z:Seed (Fin m) T (ZMod Q)) (B:Boards S n Q)
    (thin:∀j:Round S n,(j.val < i.val) → (common (rows i) (rows j)).card≤k):
    ∃C:Circuit (Fin (Width m Q)),C.gates≤span i.val Q*(11*2^(k*bits Q))+(B i).gates ∧
    ∀u y,C.eval (payload u y)=(B i).eval (query i (responses rows H (overwrite (rows i) z u)) (fin y)):=by
  choose C price read_ using per_wire rows H i z thin
  let b:=Boards.vector (Fin (Width m Q)) (span i.val Q) C
  have ex:=Boards.vector_exact (span i.val Q) C
  refine ⟨b.compose (B i),Nat.add_le_add_right ?_ _,?_⟩
  · calc b.gates=∑l,(C l).gates:=ex.1
         _≤∑_l:Fin (span i.val Q),11*2^(k*bits Q):=Finset.sum_le_sum (fun l _=>price l)
         _=_:=by simp
  · intro u y;rw [CircuitWilliams.Board.composed,ex.2];exact congrArg (B i).eval (funext (fun l=>read_ l u y))
end Paper7.WilliamsIKW.NW
#print axioms Paper7.WilliamsIKW.NW.obstruction_circuit

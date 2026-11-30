import Paper7.WordClassAdviceTableau
import Paper7.DNNFOriginalBitRead

namespace Paper7.WordClass.Advice
open ReductionLanguages WordSimulation BitStream DNNF.OrdinaryFile.Writer Physical
set_option maxHeartbeats 800000

/-- One binary index is supplied as additional input wires. Its length
is the ceiling binary logarithm of the number of output positions. -/
def IndexedCircuits {α:Type} (s:α→W) (q:ℕ→ℕ) (f:(a:α)→Fin (q (s a).length)→Bool):Prop:=
  ∃c:(n:ℕ)→Block (Fin n⊕Fin (addressWidth (q n))) Unit,
    PolyBound (fun n=>n+addressWidth (q n)+(c n).gates) ∧
    ∀a (i:Fin (q (s a).length)),(c (s a).length).run (Sum.elim (s a).get (addressBits i)) ()=f a i

def select (c:Block (Fin n) (Fin q)):Block (Fin n⊕Fin (addressWidth q)) Unit:=
  (Block.fork (.seq (.wire Sum.inl) c) (.wire Sum.inr)).seq (readAt q Sum.inr Sum.inl)

theorem select_value (c:Block (Fin n) (Fin q)) (x:Fin n→Bool) (j:Fin q):
    (select c).run (Sum.elim x (addressBits j)) ()=c.run x j:=by
  exact readAt_run q Sum.inr Sum.inl (Sum.elim (c.run x) (addressBits j)) j rfl

theorem select_cost (c:Block (Fin n) (Fin q)):
    (select c).gates=c.gates+q*(addressWidth q+3)+1:=by
  simp only [select,Block.gates,readAt_cost]
  omega

def pins (n:ℕ) (b:Fin w→Bool):Block (Fin n) (Fin n⊕Fin w):=
  .fork (.wire id) ((Block.fork (.constant false) (.constant true)).project (fun j=>if b j then .inr () else .inl ()))

theorem pins_value (n:ℕ) (b:Fin w→Bool) (x:Fin n→Bool):(pins n b).run x=Sum.elim x b:=by
  funext j
  cases j with
  | inl i=>rfl
  | inr i=>cases h:b i <;>simp [pins,Block.run,h]

def parallel (q:ℕ) (c:Block (Fin n⊕Fin (addressWidth q)) Unit):Block (Fin n) (Fin q):=
  Block.vector q fun i=>(pins n (addressBits i)).seq c

theorem parallel_value (c:Block (Fin n⊕Fin (addressWidth q)) Unit) (x:Fin n→Bool) (i:Fin q):
    (parallel q c).run x i=c.run (Sum.elim x (addressBits i)) ():=by
  simp only [parallel,Block.run_vector,Block.run,pins_value]

theorem parallel_cost (c:Block (Fin n⊕Fin (addressWidth q)) Unit):
    (parallel q c).gates=q*(2+c.gates):=by
  simp [parallel,Block.gates_vector,pins,Block.gates]

theorem index_equivalence {s:α→W} {q:ℕ→ℕ} (qs:PolyBound q) (f:(a:α)→Fin (q (s a).length)→Bool):
    OutputCircuits s q f ↔ IndexedCircuits s q f:=by
  have addr:PolyBound (fun n=>addressWidth (q n)):=qs.dominated (fun n=>WeightedRaw.Addresses.width_le _)
  constructor
  · rintro ⟨c,small,h⟩
    have g:PolyBound (fun n=>(c n).gates):=small.dominated (fun n=>by omega)
    refine ⟨fun n=>select (c n),?_,?_⟩
    · apply ((PolyBound.identity.add addr).add ((g.add (qs.mul (addr.add (PolyBound.constant 3)))).add (PolyBound.constant 1))).dominated
      intro n;rw [select_cost];exact le_rfl
    · intro a i
      exact (select_value _ _ _).trans (congrFun (h a) i)
  · rintro ⟨c,small,h⟩
    have g:PolyBound (fun n=>(c n).gates):=small.dominated (fun n=>by omega)
    refine ⟨fun n=>parallel (q n) (c n),?_,?_⟩
    · apply ((PolyBound.identity.add qs).add (qs.mul ((PolyBound.constant 2).add g))).dominated
      intro n;rw [parallel_cost];exact le_rfl
    · intro a;funext i
      exact (parallel_value _ _ _).trans (h a i)

end Paper7.WordClass.Advice
#print axioms Paper7.WordClass.Advice.index_equivalence

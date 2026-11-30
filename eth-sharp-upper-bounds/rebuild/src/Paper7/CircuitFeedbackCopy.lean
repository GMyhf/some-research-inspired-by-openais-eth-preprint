import Paper7.CircuitFeedbackNextMask
import Paper7.CircuitFeedbackGateTest

namespace Paper7.CircuitBlocks.Feedback.Search
open Boundary Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

theorem gateAt (a b t:Term k) (f:Bool→Bool→Bool) (v:Fin k→ℕ) (m:ℤ→Bool) (j:ℕ):
    rows 0 m ((gateTemplate a b t f).rows v) j=(if j=t.eval v then f (m (a.eval v)) (m (b.eval v)) else m j):=by
  change writeRow 0 m (gate (a.eval v) (b.eval v) (t.eval v) f) j=_
  simp only [NativeBinary.gate_value,Int.ofNat_inj]

def copy (N S D:Term k):Family k:=
  let i:=last k;let a:=S.up.plus i;let b:=D.up.plus i
  .each N (gateTemplate a a b (fun x _=>x))

theorem copied (N S D:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (separate:D.eval v+N.eval v≤S.eval v):
    let out:=rows 0 m ((copy N S D).rows v)
    (∀i<N.eval v,out (D.eval v+i:ℕ)=m (S.eval v+i:ℕ)) ∧
    (∀j:ℕ,j<D.eval v ∨ D.eval v+N.eval v ≤ j → out j=m j):=by
  let d:=D.eval v;let s:=S.eval v;let n:=N.eval v
  let state_:=fun i (z:ℤ→Bool)=>(∀j < i,z (d+j:ℕ)=m (s+j:ℕ)) ∧ (∀j:ℕ,j<d ∨ d+i ≤ j → z j=m j)
  let a:=S.up.plus (last k);let b:=D.up.plus (last k);let job:=gateTemplate a a b (fun x _=>x)
  have go:=loop N job v m state_ (by exact ⟨by intro j hj;omega,fun _ _=>rfl⟩) (by
    intro i hi old pre;let e:=CounterCode.Stmt.Emitter.extend v i
    have aa:a.eval e=s+i:=by change S.up.eval e+(last k).eval e=_;rw [Term.lifted,last_value]
    have bb:b.eval e=d+i:=by change D.up.eval e+(last k).eval e=_;rw [Term.lifted,last_value]
    refine ⟨?_,?_⟩
    · intro j hj;rw [gateAt,aa,bb];by_cases same:j=i
      · subst j;rw [if_pos rfl];apply pre.2;right;change d+n≤s at separate;change i<n at hi;omega
      · rw [if_neg (by omega)];exact pre.1 j (by omega)
    · intro j hj;rw [gateAt,bb,if_neg (by rcases hj with l|r <;>omega)]
      apply pre.2;rcases hj with l|r
      · exact Or.inl l
      · exact Or.inr (by omega))
  exact go

def chooseBits (N flag old next_ target:Term k):Family k:=lineWrite N target
  (Formula.choose (.bit flag.up) (lineBit old.up (last k)) (lineBit next_.up (last k)))

theorem chosen (N flag old next_ target:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (n:ℕ) (ok:Bool) (a b:ℕ→Bool)
    (len:N.eval v=n) (ff:flag.eval v<target.eval v) (fa:old.eval v+n≤target.eval v) (fb:next_.eval v+n≤target.eval v)
    (flag_:m (flag.eval v)=ok) (first_:Line m (old.eval v) n a) (second:Line m (next_.eval v) n b):
    let out:=rows 0 m ((chooseBits N flag old next_ target).rows v)
    Line out (target.eval v) n (if ok then a else b) ∧ agree (target.eval v) out m:=by
  rw [←len];apply line_result;intro i hi;let e:=CounterCode.Stmt.Emitter.extend v i
  have f:(Formula.bit flag.up).Yields e m (target.eval v) ok:=bit_yields flag.up e m (by rwa [Term.lifted]) (by rw [Term.lifted];exact flag_)
  have x:=line_at old.up (last k) e m n (target.eval v) a (by rwa [Term.lifted]) (by rw [last_value,←len];exact hi) (by rwa [Term.lifted])
  have y:=line_at next_.up (last k) e m n (target.eval v) b (by rwa [Term.lifted]) (by rw [last_value,←len];exact hi) (by rwa [Term.lifted])
  rw [last_value] at x y
  cases ok <;>exact choose_yields _ _ _ f x y

end Paper7.CircuitBlocks.Feedback.Search
#print axioms Paper7.CircuitBlocks.Feedback.Search.copied
#print axioms Paper7.CircuitBlocks.Feedback.Search.chosen


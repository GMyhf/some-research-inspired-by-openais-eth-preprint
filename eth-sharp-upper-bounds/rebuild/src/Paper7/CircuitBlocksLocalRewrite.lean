import Paper7.CircuitBlocksLocalRankReads
import Paper7.QuadraticVerifierPhysicalGateEvaluator

namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open Source NativeBinary CircuitEncoding SharedCircuit TruthCNF CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical.GateQueries
open QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def recordBit (bw start_ home port t j:Term k):Formula k:=
  choose (lineBit home t) (.bit (numbered start_ (stepWidth bw) t j))
    (whenEq j (.constant 2) (lineBit port t) (.fixed false))
def remake (G B start_ home port dst:Term k):Family k:=
  storeGrid G (stepWidth B) dst (recordBit B.up.up start_.up.up home.up.up port.up.up (line k) (col k))

def altered (own val_:Fin g→Bool) (i:Fin g):Option Bool:=if own i then none else some (val_ i)

theorem record_value (bw start_ home port t j:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (dst:ℕ)
    (p:Program (Gate (Fin w)) g) (own z:Fin g→Bool) (a:Fin g) (group:t.eval v=a.val)
    (col_:j.eval v<6+2*bw.eval v) (fits:start_.eval v+g*(6+2*bw.eval v)≤dst)
    (loc:home.eval v+g≤dst) (space:port.eval v+g≤dst)
    (known:∀i:Fin g,m (home.eval v+i.val:ℕ)=own i) (value:∀i:Fin g,m (port.eval v+i.val:ℕ)=z i)
    (raw:view m (start_.eval v) (g*(6+2*bw.eval v))=Code.block (bw.eval v) (table p (fun _=>none))):
    (recordBit bw start_ home port t j).Yields v m dst (byte (page (bw.eval v) (table p (altered own z)) a) (j.eval v)):=by
  let page_:=page (bw.eval v) (table p (fun _=>none)) a
  have origin:=((pages (bw.eval v) (table p (fun _=>none)) m (start_.eval v)).mp raw) a
  have read_:=byte_view _ _ _ _ origin _ col_
  have ix:t.eval v<g:=group ▸ a.isLt
  have loc_:(numbered start_ (stepWidth bw) t j).eval v=start_.eval v+a.val*(6+2*bw.eval v)+j.eval v:=by rw [numbered_value,group,stepWidth_value]
  have orig:=bit_yields (numbered start_ (stepWidth bw) t j) v m (dst:=dst)
    (loc_ ▸ (within (start_.eval v) g (6+2*bw.eval v) _ _ a.isLt col_).trans_le fits) (loc_ ▸ read_)
  have flag_:(lineBit home t).Yields v m dst (own a):=bit_yields _ _ _ (by change home.eval v+t.eval v<dst;omega)
    (by change m (home.eval v+t.eval v:ℕ)=_;rw [group];exact known a)
  have bit_:(lineBit port t).Yields v m dst (z a):=bit_yields _ _ _ (by change port.eval v+t.eval v<dst;omega)
    (by change m (port.eval v+t.eval v:ℕ)=_;rw [group];exact value a)
  have foreign_:=lift_eq j (.constant 2) (lineBit port t) (.fixed false) bit_ (fixed_yields false v m dst)
  have result:=choose_yields _ _ _ flag_ orig foreign_
  rw [page_override];cases eq:own a <;>simpa only [recordBit,altered,eq,if_true,if_false,constant_byte,Term.eval,Bool.false_eq_true] using result

theorem remade (G B start_ home port dst:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Program (Gate (Fin w)) g)
    (own z:Fin g→Bool) (gs:G.eval v=g) (fits:start_.eval v+g*(6+2*B.eval v)≤dst.eval v)
    (loc:home.eval v+g≤dst.eval v) (space:port.eval v+g≤dst.eval v)
    (known:∀i:Fin g,m (home.eval v+i.val:ℕ)=own i) (value:∀i:Fin g,m (port.eval v+i.val:ℕ)=z i)
    (raw:view m (start_.eval v) (g*(6+2*B.eval v))=Code.block (B.eval v) (table p (fun _=>none))):
    let out:=rows 0 m ((remake G B start_ home port dst).rows v)
    view out (dst.eval v) (g*(6+2*B.eval v))=Code.block (B.eval v) (table p (altered own z)) ∧ agree (dst.eval v) out m:=by
  let Q:=table p (altered own z);let n:=6+2*B.eval v
  let F:=recordBit B.up.up start_.up.up home.up.up port.up.up (line k) (col k)
  let pred:=fun i h:ℕ=>if ht:i<g then byte (page (B.eval v) Q ⟨i,ht⟩) h else false
  have booked:=stored_grid G (stepWidth B) dst F v m pred (by
    intro i hi h hh;let e:=inside v i h;have ix:i<g:=hi.trans_eq gs
    have dim:(stepWidth B).eval v=n:=stepWidth_value ..
    have exec:=record_value B.up.up start_.up.up home.up.up port.up.up (line k) (col k) e m (dst.eval v) p own z ⟨i,ix⟩ (li ..)
      (by simpa only [co,twice,e] using hh.trans_eq dim) (by simpa only [e,twice] using fits) (by simpa only [e,twice] using loc)
      (by simpa only [e,twice] using space) (by simpa only [e,twice] using known) (by simpa only [e,twice] using value) (by simpa only [e,twice] using raw)
    simpa only [pred,dif_pos ix,F,e,co,twice,Q] using exec)
  refine ⟨(pages (B.eval v) Q _ _).mpr ?_,booked.2⟩;intro i
  apply read_view _ _ _ _ (page_length ..);intro j hj
  simpa only [pred,dif_pos i.isLt,stepWidth_value] using booked.1 i.val (gs ▸ i.isLt) j (by rwa [stepWidth_value])

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.remade


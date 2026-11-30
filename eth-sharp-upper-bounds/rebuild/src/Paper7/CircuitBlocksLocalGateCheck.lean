import Paper7.CircuitBlocksLocalGateExecution
import Paper7.CircuitBlocksLocalVerdict
import Paper7.QuadraticVerifierPhysicalGatePort

namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open SharedCircuit TruthCNF Source NativeBinary CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def issue (H A V Z F:Formula k):Formula k:=binary (· && ·) H (binary (· || ·)
  (binary (· && ·) A (binary (fun v z=>!(v==z)) V Z)) (binary (fun o v=>o && !v) F V))
theorem issue_value (H A V Z F:Formula k) (v:Fin k→ℕ) (m:ℤ→Bool) (dst:ℕ) (h a val_ z f:Bool)
    (hh:H.Yields v m dst h) (ha:A.Yields v m dst a) (hv:V.Yields v m dst val_) (hz:Z.Yields v m dst z) (hf:F.Yields v m dst f):
    (issue H A V Z F).Yields v m dst (badRow h a val_ z f):=binary_results _ _ _ hh (binary_results _ _ _
      (binary_results _ _ _ ha (binary_results _ _ _ hv hz)) (binary_results _ _ _ hf hv))

def inspectGate (G home pin pv stack outputs t:Term k):Formula k:=issue (lineBit home t) (lineBit pin t)
  (.bit (atWire stack G t)) (lineBit pv t) (lineBit outputs t)
def quiet (G home pin pv stack outputs:Term k):Formula k:=binary (fun z _=>!z)
  (Formula.any G (inspectGate G.up home.up pin.up pv.up stack.up outputs.up (last k))) (.fixed false)

theorem seen_bit (a t:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (dst n:ℕ) (i:Fin n) (f:Fin n→Bool)
    (id_:t.eval v=i.val) (space:a.eval v+n≤dst) (all_:∀j:Fin n,m (a.eval v+j.val:ℕ)=f j):
    (lineBit a t).Yields v m dst (f i):=by
  apply bit_yields
  · change a.eval v+t.eval v<dst;have h:=i.isLt;omega
  · change m (a.eval v+t.eval v:ℕ)=_;rw [id_];exact all_ i

theorem check_value (G home pin pv stack outputs:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (dst:ℕ) (g:ℕ) (h a val_ z f:Fin g→Bool)
    (gs:G.eval v=g) (hroom:home.eval v+g≤dst) (proom:pin.eval v+g≤dst) (vroom:pv.eval v+g≤dst)
    (sroom:stack.eval v+6*g≤dst) (oroom:outputs.eval v+g≤dst)
    (hosts:∀i:Fin g,m (home.eval v+i.val:ℕ)=h i) (pins:∀i:Fin g,m (pin.eval v+i.val:ℕ)=a i)
    (values:∀i:Fin g,m (ExplicitFile.index_ (stack.eval v) g i.val)=val_ i)
    (supplied:∀i:Fin g,m (pv.eval v+i.val:ℕ)=z i) (named:∀i:Fin g,m (outputs.eval v+i.val:ℕ)=f i):
    (quiet G home pin pv stack outputs).Yields v m dst (!(List.finRange g).any (fun i=>badRow (h i) (a i) (val_ i) (z i) (f i))):=by
  let body_:=inspectGate G.up home.up pin.up pv.up stack.up outputs.up (last k)
  let bad:=fun i:Fin g=>badRow (h i) (a i) (val_ i) (z i) (f i)
  have all_:=some_fin G body_ v m dst g bad gs (by
    intro i;let e:=CounterCode.Stmt.Emitter.extend v i.val;let t:=last k
    have addr:(atWire stack.up G.up t).eval e=ExplicitFile.index_ (stack.eval v) g i.val:=by rw [atWire_value,Term.lifted,Term.lifted,gs,last_value]
    have read_ (A:Term k) (bits:Fin g→Bool) (fit:A.eval v+g≤dst) (stored:∀i:Fin g,m (A.eval v+i.val:ℕ)=bits i):
        (lineBit A.up t).Yields e m dst (bits i):=seen_bit A.up t e m dst g i bits (last_value ..) (by rwa [Term.lifted]) (by simpa only [e,Term.lifted] using stored)
    exact issue_value _ _ _ _ _ e m dst _ _ _ _ _ (read_ home h hroom hosts) (read_ pin a proom pins)
      (bit_yields _ _ _ (addr ▸ (gateIndex_lt _ _ i).trans_le sroom) (addr ▸ values i)) (read_ pv z vroom supplied) (read_ outputs f oroom named))
  exact binary_results (fun x _=>!x) _ _ all_ (fixed_yields false v m dst)

def check (W G B ptr home pin pv stack named:Term k):Family k:=
  let u:=W.plus G;let dest:=named.plus u
  .seq (labels u B ptr named) ((quiet G (home.plus W) (pin.plus W) (pv.plus W) stack (named.plus W)).source dest)

theorem checked (W G B ptr home pin pv stack named:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (O:Owners w g b) (p:Program (Gate (Fin w)) g)
    (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool) (x:Fin (hidden O p j)→Bool) (wi:W.eval v=w) (gs:G.eval v=g)
    (pointer:ExplicitAddress.numeric m (ptr.eval v) (B.eval v)=w+o.val) (ps:ptr.eval v+B.eval v≤named.eval v)
    (hs:home.eval v+(w+g)≤named.eval v) (ars:pin.eval v+(w+g)≤named.eval v) (vs:pv.eval v+(w+g)≤named.eval v) (st:stack.eval v+6*g≤named.eval v)
    (owners:Line m (home.eval v) (w+g) (fun s=>realOwner O s j.val)) (flags:Line m (pin.eval v) (w+g) (marks O p j))
    (supplied:∀t:Fin g,m (pv.eval v+(w+t.val):ℕ)=portBit O p j Y (.inr t)) (values:∀t:Fin g,m (ExplicitFile.index_ (stack.eval v) g t.val)=localValues O p j Y x t):
    let dst:=named.plus (W.plus G);let out:=rows 0 m ((check W G B ptr home pin pv stack named).rows v)
    out (dst.eval v)=verdict O p j o Y x ∧ agree (named.eval v) out m:=by
  let u:=W.plus G;let dst:=named.plus u;let m1:=rows 0 m ((labels u B ptr named).rows v)
  have size:u.eval v=w+g:=congrArg₂ Nat.add wi gs
  have room:dst.eval v=named.eval v+(w+g):=congrArg (named.eval v+·) size
  have plus_ (a:Term k):(a.plus W).eval v=a.eval v+w:=congrArg (a.eval v+·) wi
  obtain ⟨data,keep⟩:=label_values u B ptr named v m (w+o.val) ps pointer
  let val_:=localValues O p j Y x;let H:=fun t:Fin g=>decide (O.gate t=j);let A:=fun t:Fin g=>marks O p j (w+t.val)
  let Z:=fun t:Fin g=>portBit O p j Y (.inr t);let Q:=fun t:Fin g=>decide (t=o)
  have read_ (a:Term k) (f:Fin g→Bool) (space:a.eval v+(w+g)≤named.eval v) (holds:∀i:Fin g,m (a.eval v+(w+i.val):ℕ)=f i):
      ∀i:Fin g,m1 ((a.plus W).eval v+i.val:ℕ)=f i:=by
    intro i;rw [plus_,Nat.add_assoc];exact (keep _ (by have:=i.isLt;omega)).trans (holds i)
  have ok:=check_value G (home.plus W) (pin.plus W) (pv.plus W) stack (named.plus W) v m1 (dst.eval v) g H A val_ Z Q gs
    (by rw [plus_,room];omega) (by rw [plus_,room];omega) (by rw [plus_,room];omega) (by rw [room];omega) (by rw [plus_,room];omega)
    (read_ home H hs (fun t=>(owners (addr (w:=w) (.inr t)) (addr_lt (.inr t))).trans (own_bit O j (.inr t))))
    (read_ pin A ars (fun t=>flags _ (Nat.add_lt_add_left t.isLt w)))
    (fun t=>(keep _ ((gateIndex_lt (stack.eval v) g t).trans_le st)).trans (values t)) (read_ pv Z vs supplied) (by
      intro t;rw [plus_,Nat.add_assoc];have result:=data (w+t.val) (by rw [size];exact Nat.add_lt_add_left t.isLt w)
      apply result.trans;apply Bool.eq_iff_iff.mpr;simp only [Q,decide_eq_true_eq,Nat.add_left_cancel_iff,Fin.val_inj];exact eq_comm)
  let recipe:=quiet G (home.plus W) (pin.plus W) (pv.plus W) stack (named.plus W)
  have yes:recipe.value v m1=verdict O p j o Y x:=ok.2
  obtain ⟨written,old⟩:=ResidueVerdict.formula (dst.eval v) recipe dst v m1 ok.1 le_rfl m1 (fun _ _=>rfl)
  simp only [check,Family.rows,rows_append];exact ⟨written.trans yes,fun i hi=>(old i (by rw [room];omega)).trans (keep i hi)⟩

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.checked


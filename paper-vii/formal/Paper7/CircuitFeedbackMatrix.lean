import Paper7.CircuitFeedbackScopes
import Paper7.CircuitBlocksBoundaryRecipients

namespace Paper7.CircuitBlocks.Feedback.Matrix
open SharedCircuit TruthCNF Boundary Boundary.Source
open NativeBinary CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical.GateQueries
open QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def touches (w:ℕ) (used:ℕ→ℕ→Bool) (i a:ℕ):Bool:=decide (w+i=a) || used i a
def initial (w g:ℕ) (cut:ℕ→Bool) (used:ℕ→ℕ→Bool) (a b:ℕ):Bool:=
  decide (a=b) || ((!cut a && !cut b) && (List.range g).any (fun i=>touches w used i a && touches w used i b))

theorem address_inj (a b:Signal w g):addr a=addr b↔a=b:=by
  refine ⟨fun h=>?_,congrArg _⟩
  have z:(⟨addr a,addr_lt a⟩:Fin (w+g))=⟨addr b,addr_lt b⟩:=Fin.ext h
  simpa only [unrank_addr] using congrArg (unrank (w:=w) (g:=g)) z

theorem touches_scope (p:Graph w g) (i:Fin g) (s:Signal w g):
    touches w (valueAt p) i.val (addr s)=true↔s∈scope p i:=by
  rw [touches,Bool.or_eq_true,decide_eq_true_eq,intended,scope,List.mem_cons,operand_iff]
  have eq:w+i.val=addr s↔Sum.inr i=s:=address_inj (.inr i) s
  exact or_congr (eq.trans eq_comm) Iff.rfl

def encodedCut (X:Cut w g) (i:ℕ):Bool:=if h:i<w+g then X (unrank ⟨i,h⟩) else false
theorem encoded (X:Cut w g) (s:Signal w g):encodedCut X (addr s)=X s:=by rw [encodedCut,dif_pos (addr_lt s),unrank_addr]

theorem initial_scope (p:Graph w g) (X:Cut w g) (a b:Signal w g):
    initial w g (encodedCut X) (valueAt p) (addr a) (addr b)=floyd (adjacent p X) [] a b:=by
  apply Bool.eq_iff_iff.mpr
  simp only [initial,floyd,Bool.or_eq_true,decide_eq_true_eq,address_inj,Bool.and_eq_true,
    Bool.not_eq_true',encoded,List.any_eq_true,List.mem_range,edges,and_assoc]
  apply or_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl
  constructor
  · rintro ⟨i,hi,l,r⟩;let I:Fin g:=⟨i,hi⟩
    exact ⟨I,(touches_scope p I a).mp l,(touches_scope p I b).mp r⟩
  · rintro ⟨i,l,r⟩;exact ⟨i.val,i.isLt,(touches_scope p i a).mpr l,(touches_scope p i b).mpr r⟩

def member (W U D I A:Term k):Formula k:=
  binary (· || ·) (eqBit (W.plus I) A) (cell D U I A)
def entry (W G U D X A B:Term k):Formula k:=
  let i:=last k
  let pair:=binary (· && ·) (member W.up U.up D.up i A.up) (member W.up U.up D.up i B.up)
  let outside:=binary (fun x y=>!x && !y) (.bit (X.plus A)) (.bit (X.plus B))
  binary (· || ·) (eqBit A B) (binary (· && ·) outside (Formula.any G pair))
def code (W G U D X H:Term k):Family k:=storeGrid U U H (entry W.up.up G.up.up U.up.up D.up.up X.up.up (line k) (col k))

theorem member_value (W U D I A:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (b g:ℕ) (used:ℕ→ℕ→Bool)
    (row:I.eval v<g) (column:A.eval v<U.eval v) (space:D.eval v+g*U.eval v≤b) (data_:Board m (D.eval v) g (U.eval v) used):
    (member W U D I A).Yields v m b (touches (W.eval v) used (I.eval v) (A.eval v)):=by
  exact binary_results _ _ _ (equality (W.plus I) A v m b) (at_cell D U I A v m b _ _ _ _ _ used rfl rfl rfl rfl row column space data_)

theorem entry_value (W G U D X A B:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (dst:ℕ) (cut:ℕ→Bool) (used:ℕ→ℕ→Bool)
    (a:A.eval v<U.eval v) (b:B.eval v<U.eval v) (rs:D.eval v+G.eval v*U.eval v≤dst) (cs:X.eval v+U.eval v≤dst)
    (data_:Board m (D.eval v) (G.eval v) (U.eval v) used) (flags:∀i<U.eval v,m (X.eval v+i:ℕ)=cut i):
    (entry W G U D X A B).Yields v m dst (initial (W.eval v) (G.eval v) cut used (A.eval v) (B.eval v)):=by
  apply binary_results _ _ _ (equality A B v m dst)
  apply binary_results
  · apply binary_results
    · exact bit_yields (X.plus A) v m (by change X.eval v+A.eval v<dst;omega) (flags _ a)
    · exact bit_yields (X.plus B) v m (by change X.eval v+B.eval v<dst;omega) (flags _ b)
  · apply any_results;intro i hi;let e:=CounterCode.Stmt.Emitter.extend v i
    apply binary_results
    · simpa only [e,Term.lifted,last_value] using member_value W.up U.up D.up (last k) A.up e m dst (G.eval v) used (by simpa only [e,last_value] using hi) (by simpa only [e,Term.lifted] using a) (by simpa only [e,Term.lifted] using rs) (by simpa only [e,Term.lifted] using data_)
    · simpa only [e,Term.lifted,last_value] using member_value W.up U.up D.up (last k) B.up e m dst (G.eval v) used (by simpa only [e,last_value] using hi) (by simpa only [e,Term.lifted] using b) (by simpa only [e,Term.lifted] using rs) (by simpa only [e,Term.lifted] using data_)

theorem written (W G U D X H:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cut:ℕ→Bool) (used:ℕ→ℕ→Bool)
    (rs:D.eval v+G.eval v*U.eval v≤H.eval v) (cs:X.eval v+U.eval v≤H.eval v)
    (data_:Board m (D.eval v) (G.eval v) (U.eval v) used) (flags:∀i<U.eval v,m (X.eval v+i:ℕ)=cut i):
    Frames m (H.eval v) (U.eval v) (U.eval v) (initial (W.eval v) (G.eval v) cut used) (rows 0 m ((code W G U D X H).rows v)):=by
  apply stored_grid;intro i hi j hj
  simpa only [twice,li,co] using entry_value W.up.up G.up.up U.up.up D.up.up X.up.up (line k) (col k) (inside v i j) m (H.eval v) cut used
    (by simpa only [li,twice] using hi) (by simpa only [co,twice] using hj) (by simpa only [twice] using rs) (by simpa only [twice] using cs) (by simpa only [twice] using data_) (by simpa only [twice] using flags)

end Paper7.CircuitBlocks.Feedback.Matrix
#print axioms Paper7.CircuitBlocks.Feedback.Matrix.initial_scope
#print axioms Paper7.CircuitBlocks.Feedback.Matrix.written


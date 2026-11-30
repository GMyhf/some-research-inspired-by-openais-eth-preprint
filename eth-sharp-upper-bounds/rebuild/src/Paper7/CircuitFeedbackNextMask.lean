import Paper7.CircuitFeedbackOpportunities

namespace Paper7.CircuitBlocks.Feedback.Successor
open Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation CircuitLanguages.Relativized
open QuadraticVerifier.RankReduction.Physical.GateQueries
open QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def output (N old sites I:Term k):Formula k:=
  Formula.choose (fromBit N sites (plus1 I)) (lineBit old I) (lineBit sites I)
def nextLine (N old sites dest:Term k):Family k:=
  lineWrite N dest (output N.up old.up sites.up (last k))

theorem moved (N old sites dest:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (xs:List Bool) (k_:ℕ)
    (len:xs.length=N.eval v) (room:old.eval v+xs.length≤dest.eval v) (low:sites.eval v+xs.length≤dest.eval v)
    (src:Line m (old.eval v) xs.length (bit xs)) (can:Line m (sites.eval v) xs.length (viable k_ xs)):
    let out:=rows 0 m ((nextLine N old sites dest).rows v)
    Line out (dest.eval v) (N.eval v) (bit (move k_ xs).2) ∧ agree (dest.eval v) out m:=by
  apply line_result;intro i hi;let e:=CounterCode.Stmt.Emitter.extend v i;let j:=last k
  have idx:j.eval e=i:=last_value ..
  have b:(lineBit old.up j).Yields e m (dest.eval v) (bit xs i):=by
    simpa only [idx] using line_at old.up j e m xs.length (dest.eval v) (bit xs) (by rwa [Term.lifted]) (by rw [idx,len];exact hi) (by rwa [Term.lifted])
  have a:(lineBit sites.up j).Yields e m (dest.eval v) (viable k_ xs i):=by
    simpa only [idx] using line_at sites.up j e m xs.length (dest.eval v) (viable k_ xs) (by rwa [Term.lifted]) (by rw [idx,len];exact hi) (by rwa [Term.lifted])
  have off:(plus1 j).eval e=i+1:=congrArg (·+1) idx
  have after_:=from_value N.up sites.up (plus1 j) e m (dest.eval v) k_ xs (by rwa [Term.lifted])
    (by simpa only [e,Term.lifted,←len] using low) (by rwa [Term.lifted])
  rw [off] at after_;rw [moved_bit k_ xs i (hi.trans_eq len.symm)]
  exact choose_yields _ _ _ after_ b a

def sitesAt (A N:Term k):=A.plus (span N)
def nextAt (A N:Term k):=(sitesAt A N).plus N
def moreAt (A N:Term k):=(nextAt A N).plus N
def generate (N K X A:Term k):Family k:=
  let sites:=sitesAt A N;let fresh:=nextAt A N;let more:=moreAt A N
  .seq (rankBook X A N) (.seq (opportunities N K X A sites) (.seq (nextLine N X sites fresh) ((fromBit N sites (.constant 0)).source more)))

theorem generated (N K X A:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (xs:List Bool)
    (len:xs.length=N.eval v) (space:X.eval v+xs.length≤A.eval v) (old:Line m (X.eval v) xs.length (bit xs)):
    let out:=rows 0 m ((generate N K X A).rows v);let p:=move (K.eval v) xs
    Line out ((nextAt A N).eval v) xs.length (bit p.2) ∧ out ((moreAt A N).eval v)=p.1 ∧ agree (A.eval v) out m:=by
  let n:=xs.length;let sites:=sitesAt A N;let fresh:=nextAt A N;let more:=moreAt A N
  have s:sites.eval v=A.eval v+(n+1)*(n+1):=by change A.eval v+(span N).eval v=_;rw [Matrix.span_value,←len]
  have b:fresh.eval v=sites.eval v+n:=congrArg (sites.eval v+·) len.symm
  have z:more.eval v=fresh.eval v+n:=congrArg (fresh.eval v+·) len.symm
  let m1:=rows 0 m ((rankBook X A N).rows v);let m2:=rows 0 m1 ((opportunities N K X A sites).rows v);let m3:=rows 0 m2 ((nextLine N X sites fresh).rows v)
  obtain ⟨r1,p1⟩:=rank_written X A N v m (bit xs) (by rwa [←len]) (by rwa [←len])
  have old1:=old.keep space p1
  obtain ⟨r2,p2⟩:=written N K X A sites v m1 xs len (by rw [←len,s];omega) (by rw [←len,s]) (by rwa [←len]) r1
  obtain ⟨r3,p3⟩:=moved N X sites fresh v m2 xs (K.eval v) len (by rw [b,s];unfold n;omega) (by rw [b]) (old1.keep (by rw [s];omega) p2) r2
  have sites3:=r2.keep (by rw [b]) p3
  let fm:=fromBit N sites (.constant 0)
  have val_:=from_value N sites (.constant 0) v m3 (more.eval v) (K.eval v) xs len (by rw [←len,z,b];omega) sites3
  obtain ⟨out_,past⟩:=ResidueVerdict.formula (more.eval v) fm more v m3 val_.1 le_rfl m3 (fun _ _=>rfl)
  rw [val_.2] at out_
  change _=from_ (K.eval v) xs 0 at out_
  rw [←moves] at out_
  simp only [generate,Family.rows,rows_append]
  refine ⟨?_,out_,fun i hi=>(past i (by rw [z,b,s];omega)).trans ((p3 i (by rw [b,s];omega)).trans ((p2 i (by rw [s];omega)).trans (p1 i hi)))⟩
  rw [←len] at r3
  exact r3.keep (by rw [z]) past

end Paper7.CircuitBlocks.Feedback.Successor
#print axioms Paper7.CircuitBlocks.Feedback.Successor.generated


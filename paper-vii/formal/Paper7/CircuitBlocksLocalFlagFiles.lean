import Paper7.CircuitBlocksLocalRankReads
import Paper7.CircuitBlocksBoundarySourceBytes

namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open Source SharedCircuit TruthCNF NativeBinary CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def project (R K A J D:Term k):Family k:=lineWrite R D (cell A.up K.up (last k) J.up)
theorem projected (R K A J D:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (f:ℕ→ℕ→Bool) (j:J.eval v<K.eval v)
    (space:A.eval v+R.eval v*K.eval v≤D.eval v) (source:Source.Board m (A.eval v) (R.eval v) (K.eval v) f):
    let out:=rows 0 m ((project R K A J D).rows v)
    Line out (D.eval v) (R.eval v) (fun i=>f i (J.eval v)) ∧ agree (D.eval v) out m:=by
  apply line_result;intro i hi;let e:=CounterCode.Stmt.Emitter.extend v i
  exact at_cell A.up K.up (last k) J.up e m (D.eval v) _ _ _ _ _ f (Term.lifted ..) (Term.lifted ..) (last_value ..) (Term.lifted ..) hi j space source

def privateFlags (W H A D:Term k):Family k:=
  lineWrite W D (binary (fun a p=>a && !p) (lineBit H.up (last k)) (lineBit A.up (last k)))
theorem private_flags (W H A D:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (size:ℕ) (owned marked:ℕ→Bool)
    (small:W.eval v≤size) (hfit:H.eval v+size≤D.eval v) (afit:A.eval v+size≤D.eval v)
    (hosts:Line m (H.eval v) size owned) (bits:Line m (A.eval v) size marked):
    let out:=rows 0 m ((privateFlags W H A D).rows v)
    Line out (D.eval v) (W.eval v) (fun i=>owned i && !marked i) ∧ agree (D.eval v) out m:=by
  apply line_result;intro i hi;let e:=CounterCode.Stmt.Emitter.extend v i
  have n:(last k).eval e=i:=last_value ..
  have y:=line_at H.up (last k) e m size (D.eval v) owned (by rwa [Term.lifted]) (by rw [n];omega) (by rwa [Term.lifted])
  have z:=line_at A.up (last k) e m size (D.eval v) marked (by rwa [Term.lifted]) (by rw [n];omega) (by rwa [Term.lifted])
  rw [n] at y z;exact binary_results _ _ _ y z

structure Arrays (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (m:ℤ→Bool) (h a z:ℕ):Prop where
  home:Line m h (w+g) (fun i=>realOwner O i j.val)
  ports:Line m a (w+g) (marks O p j)
  privateBits:Line m z w (hiddenBit O p j)

def flagFiles (W U K J owners pins dst:Term k):Family k:=
  let a:=dst.plus U;let z:=a.plus U
  .seq (project U K owners J dst) (.seq (project U K pins J a) (privateFlags W dst a z))

theorem flag_files (W U K J owners pins dst:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b)
    (wi:W.eval v=w) (dim:U.eval v=w+g) (blocks:K.eval v=b) (id_:J.eval v=j.val)
    (ownSpace:owners.eval v+(w+g)*b≤dst.eval v) (pinSpace:pins.eval v+(w+g)*b≤dst.eval v)
    (home:Source.Board m (owners.eval v) (w+g) b (realOwner O)) (known:Source.Board m (pins.eval v) (w+g) b (pinned O p)):
    let a:=dst.plus U;let z:=a.plus U;let out:=rows 0 m ((flagFiles W U K J owners pins dst).rows v)
    Arrays O p j out (dst.eval v) (a.eval v) (z.eval v) ∧ agree (dst.eval v) out m:=by
  let a:=dst.plus U;let z:=a.plus U;let h:=dst.eval v;let u:=w+g
  have av:a.eval v=h+u:=congrArg (h+·) dim;have zv:z.eval v=a.eval v+u:=congrArg (a.eval v+·) dim
  let m1:=rows 0 m ((project U K owners J dst).rows v);let m2:=rows 0 m1 ((project U K pins J a).rows v)
  let m3:=rows 0 m2 ((privateFlags W dst a z).rows v)
  have fit:J.eval v<K.eval v:=by rw [id_,blocks];exact j.isLt
  obtain ⟨line1,k1⟩:=projected U K owners J dst v m (realOwner O) fit (by rwa [dim,blocks]) (by rwa [dim,blocks])
  have pin1:=known.retain pinSpace k1
  obtain ⟨line2,k2⟩:=projected U K pins J a v m1 (pinned O p) fit (by rw [dim,blocks,av];dsimp only [h];omega) (by rwa [dim,blocks])
  rw [dim,id_] at line1 line2
  have h2:=line1.keep (by rw [av]) k2
  obtain ⟨line3,k3⟩:=private_flags W dst a z v m2 u _ _ (by rw [wi];dsimp [u];omega) (by rw [zv,av];change h+u≤h+u+u;omega) (by rw [zv]) h2 line2
  simp only [flagFiles,Family.rows,rows_append];change Arrays O p j m3 h (a.eval v) (z.eval v) ∧ agree h m3 m
  rw [wi] at line3
  exact ⟨⟨h2.keep (by rw [zv,av];change h+u≤h+u+u;omega) k3,line2.keep (by rw [zv]) k3,line3⟩,
    fun i hi=>(k3 i (by rw [zv,av];omega)).trans ((k2 i (by rw [av];omega)).trans (k1 i hi))⟩

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.flag_files


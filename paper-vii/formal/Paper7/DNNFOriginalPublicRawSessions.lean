import Paper7.DNNFOriginalPublicRawStarts

/-! Two fixed original-file computations share the same actual bytes.
Their tableaux occupy successive intervals. Every observed terminal
cell of each run remains available to the downstream Boolean program. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open WordSimulation.MultiTape ScatteredInput CounterCode.Stmt.Emitter BooleanTree Interpreter
open SourceTape.BagSource NativeBinary

structure Reader (q k : ℕ) where
  device : Machine q k 8
  control : Fin q→Bool
  port : Fin k

def Reader.program (M : Reader q k) (size base T : Term d):=ScatteredInput.program M.device M.control (sourceFields M.port size) base T
def Reader.limit (_M : Reader q k) (base T : Term d):=footprint q k 8 base T
def Reader.cell (_M : Reader q k) (base T : Term d) (i : Fin k) (j : Fin 8):=resultCell q base T i j

def pair (A : Reader q k) (B : Reader r h) (sz base t u : Term d):=Family.seq (A.program sz base t) (B.program sz (A.limit base t) u)

theorem session (A : Reader q k) (sz base T : Term d) (v : Fin d→ℕ) (xs : List Raw.Input) (size_:sz.eval v=xs.length)
    (old : ℤ→Bool) (prefix_:agree (8*xs.length) old (memory (bytes xs))) (room : 8*xs.length≤base.eval v)
    (C : Config q k 8) (known : Initial C A.port xs) (ctrl:A.control=C.register) :
    let out:=rows 0 old ((A.program sz base T).rows v)
    agree (base.eval v) out old ∧ ∀i j z,z≤T.eval v→ out (((A.cell base T i j).eval v+z:ℕ):ℤ)=(run A.device C (T.eval v)).tape i z j:=by
  let fs:=sourceFields A.port sz
  have fits:=bounded A.port sz v (8*xs.length) (by rw [size_])
  have medium (i h f) (yes:evaluated fs v i h=some f):f.valid (8*xs.length):=by
    change ((fs i h).map _)=some f at yes
    obtain ⟨f',eq_,rfl⟩:=Option.map_eq_some_iff.mp yes
    exact fits _ _ f' eq_
  have same:=state_congr A.control (evaluated fs v) (8*xs.length) medium old (memory (bytes xs)) prefix_
  have actual:state A.control (evaluated fs v) old=C:=same.trans (raw_state A.port sz v xs size_ C known _ ctrl)
  have computed:=frame A.device A.control fs base T v (bounded A.port sz v (base.eval v) (size_ ▸ room)) old old (fun _ _=>rfl)
  rw [actual] at computed;exact computed

theorem paired (A : Reader q k) (B : Reader r h) (size base t u : Term d) (v : Fin d→ℕ) (xs : List Raw.Input)
    (dim:size.eval v=xs.length) (old : ℤ→Bool) (prefix_:agree (8*xs.length) old (memory (bytes xs))) (room:8*xs.length≤base.eval v)
    (C : Config q k 8) (D : Config r h 8) (left_:Initial C A.port xs) (right_:Initial D B.port xs)
    (ac:A.control=C.register) (bc:B.control=D.register) :
    let middle:=A.limit base t
    let out:=rows 0 old ((pair A B size base t u).rows v)
    agree (base.eval v) out old ∧
      (∀i j z,z≤t.eval v→ out (((A.cell base t i j).eval v+z:ℕ):ℤ)=(run A.device C (t.eval v)).tape i z j) ∧
      ∀i j z,z≤u.eval v→ out (((B.cell middle u i j).eval v+z:ℕ):ℤ)=(run B.device D (u.eval v)).tape i z j:=by
  let mid:=rows 0 old ((A.program size base t).rows v)
  let floor:=A.limit base t
  have le:base.eval v≤floor.eval v:=after_prefix q k 8 base t v
  obtain ⟨saved,lc⟩:=session A size base t v xs dim old prefix_ room C left_ ac
  have prim:agree (8*xs.length) mid (memory (bytes xs)):=fun j hj=>(saved j (hj.trans_le room)).trans (prefix_ j hj)
  obtain ⟨kept,rc⟩:=session B size floor u v xs dim mid prim (room.trans le) D right_ bc
  dsimp only
  simp only [pair,Family.rows,Flat.rows_append]
  refine ⟨fun j hj=>(kept j (hj.trans_le le)).trans (saved j hj),?_,rc⟩
  intro i j z hz
  exact (kept _ (in_frame q base t v i j z hz)).trans (lc i j z hz)

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.paired

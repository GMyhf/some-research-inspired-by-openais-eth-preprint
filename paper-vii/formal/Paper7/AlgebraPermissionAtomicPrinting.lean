import Paper7.AlgebraPermissionAtomicTableCode

/-! Stack-machine postorder materialization of the actual sparse code.
Every physical register writes one record containing its public phase and
output width. Quotients carry the actual shift exponent. -/
namespace Paper7.AtomicPrinting
open AtomicProgram FinitePrecision AtomicCode AtomicTableCode
variable {I:Type} [DecidableEq I] {w:I→ℕ} {c p:ℕ} {L:List ℕ}
inductive Act (I:Type)
  | input (i:I) | literal (z:ℕ) | arithmetic (op:Op) | resize | quotient (k:ℕ) | read (t:ℕ)
structure Record (I:Type) where
  phase:ℕ
  width:ℕ
  act:Act I

def step (x:Cube w) (r:Record I) (stack:List ℕ):List ℕ:=match r.act,stack with
  | .input i,z=>(native w i x).val::z
  | .literal n,z=>(n%2^r.width)::z
  | .arithmetic op,b::a::z=>(op.apply (p:=r.width) (a:Word r.width) (b:Word r.width)).val::z
  | .resize,a::z=>(a%2^r.width)::z
  | .quotient k,a::z=>((a/2^k)%2^r.width)::z
  | .read t,a::z=>((a.testBit t).toNat%2^r.width)::z
  | _,_=>[]

def emit:{L:List ℕ}→{p:ℕ}→Code w c L p→List (Record I)→List (Record I)
  | _,_,.atom l i _,t=>⟨l.length,w i,.input i⟩::t
  | _,_,.lit l p _ n,t=>⟨l.length,p,.literal (n%2^p)⟩::t
  | l,p,.bin op a b,t=>emit a (emit b (⟨l.length,p,.arithmetic op⟩::t))
  | l,_,.resize q _ a,t=>emit a (⟨l.length,q,.resize⟩::t)
  | a::l,_,.shift q k _ _ src,t=>emit src (⟨(a::l).length,q,.quotient k⟩::t)
  | l,_,.read q k _ _ _ a,t=>emit a (⟨l.length,q,.read k⟩::t)

def run (x:Cube w) (records:List (Record I)) (s:List ℕ):List ℕ:=
  records.foldl (fun stack r=>step x r stack) s

theorem replay (q:Code w c L p) (t:List (Record I)) (s:List ℕ) (x:Cube w):
    run x (emit q t) s=run x t ((q.eval x).val::s):=by
  induction q generalizing t s with
  | atom=>simp [emit,run,step,Code.eval]
  | lit l q h n=>simp [emit,run,step,Code.eval,ZMod.val_natCast]
  | bin op a b ia ib=>
    rw [emit,ia,ib]
    change run x t ((op.apply _ _).val::s)=_
    simp only [ZMod.natCast_zmod_val];rfl
  | resize q hp a ia=>
    rw [emit,ia];change run x t (((a.eval x).val%2^q)::s)=_
    simp only [Code.eval,ZMod.val_natCast]
  | shift q k hp hk a ia=>
    rw [emit,ia];change run x t ((((a.eval x).val/2^k)%2^q)::s)=_
    simp only [Code.eval,publicShift,ZMod.val_natCast]
  | read q k hp real low a ia=>
    rw [emit,ia];change run x t ((((a.eval x).val.testBit k).toNat%2^q)::s)=_
    simp only [Code.eval,ZMod.val_natCast]

omit [DecidableEq I] in
theorem count (q:Code w c L p) (t:List (Record I)):(emit q t).length≤q.nodes+t.length:=by
  induction q generalizing t with
  | atom|lit=>simp [emit,Code.nodes,Nat.add_comm]
  | @bin L p op a b ea eb=>
    have u:=ea (emit b (⟨L.length,p,.arithmetic op⟩::t))
    have v:=eb (⟨L.length,p,.arithmetic op⟩::t)
    simp only [emit,Code.nodes,List.length_cons] at u v ⊢;omega
  | @resize L p q hp a ia=>
    have z:=ia (⟨L.length,q,.resize⟩::t);simp only [emit,Code.nodes,List.length_cons] at z ⊢;omega
  | @shift L a q k hp hk u ih=>
    have z:=ih (⟨(a::L).length,q,.quotient k⟩::t);simp only [emit,Code.nodes,List.length_cons] at z ⊢;omega
  | @read L p q k hp real low a ia=>
    have z:=ia (⟨L.length,q,.read k⟩::t);simp only [emit,Code.nodes,List.length_cons] at z ⊢;omega

theorem original (l:List (Row w p)) (c:ℕ) (L:List ℕ) (hp:0<p) (W:ℕ)
    (legal:∀r∈l,admissible L.sum c r) (bound:∀r∈l,∀b∈r.1,w b.1≤W):
    let q:=program c L hp l
    (∀x,run x (emit q []) []=[(AtomicNormal.table (l.map (fun r=>(r.1.toFinset,r.2))) x).val]) ∧
      (emit q []).length≤3*positions l*(L.length+12)+13*l.length+1 ∧ q.peak≤p+W:=by
  dsimp only
  obtain ⟨_,val,nodes,width⟩:=AtomicTableCode.original l c L hp W legal bound
  refine ⟨fun x=>?_,?_,width⟩
  · rw [replay,val];rfl
  · have n:(emit (program c L hp l) []).length≤(program c L hp l).nodes:=by simpa using count (program c L hp l) []
    exact n.trans nodes

#print axioms replay
#print axioms original
end Paper7.AtomicPrinting

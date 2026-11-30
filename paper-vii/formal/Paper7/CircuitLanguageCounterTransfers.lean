import Paper7.WordMultiTapeCounterCopy

/-! Small fixed sequences of charged register transfers used between
larger physical kernels. The interpreter exposes every scratch-zero
precondition, saved register and exact elapsed count. -/
namespace Paper7.CircuitLanguages.Preparation.Transfer
open WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt
inductive Op (k : ℕ) where
  | inc (i : Fin k)
  | dec (i : Fin k)
  | clear (i : Fin k)
  | move (i j : Fin k) (ne : i≠j:=by decide)
  | copyAdd (i j q : Fin k) (ij : i≠j:=by decide) (iq : i≠q:=by decide) (jq : j≠q:=by decide)

def Op.code : Op k→Stmt Z k
  | .inc i=>.inc i | .dec i=>.dec i | .clear i=>Stmt.clear i | .move i j _=>Stmt.move i j
  | .copyAdd i j q _ _ _=>Stmt.copyAdd i j q
def Op.after (o : Op k) (s : Store Z k) := match o with
  | .inc i=>s.set i (s.reg i+1) | .dec i=>s.set i (s.reg i-1)
  | .clear i=>s.set i 0 | .move i j _=>(s.set i 0).set j (s.reg j+s.reg i)
  | .copyAdd i j _ _ _ _=>s.set j (s.reg j+s.reg i)
def Op.price (o : Op k) (s : Store Z k) := match o with
  | .inc _ | .dec _=>1 | .clear i=>2*s.reg i+1 | .move i _ _=>3*s.reg i+1
  | .copyAdd i _ _ _ _ _=>7*s.reg i+2
def Op.ready (o : Op k) (s : Store Z k) : Prop:=match o with
  | .copyAdd _ _ q _ _ _=>s.reg q=0 | _=>True

theorem Op.runs (o : Op k) (s : Store Z k) (ready : o.ready s) : Does o.code s (o.price s) (o.after s) := by
  cases o with
  | inc i=>exact Does.inc ..
  | dec i=>exact Does.dec ..
  | clear i=>exact cleared ..
  | move i j ne=>exact moved s i j ne
  | copyAdd i j q ij iq jq=>exact copied s i j q ij iq jq ready

def code : List (Op k)→Stmt Z k | []=>.skip | x::xs=>x.code.seq (code xs)
def output : List (Op k)→Store Z k→Store Z k | [],s=>s | x::xs,s=>output xs (x.after s)
def cost : List (Op k)→Store Z k→ℕ | [],_=>1 | x::xs,s=>x.price s+cost xs (x.after s)
def ready : List (Op k)→Store Z k→Prop | [],_=>True | x::xs,s=>x.ready s ∧ ready xs (x.after s)

theorem executes (xs : List (Op k)) (s : Store Z k) (ok : ready xs s) :
    Does (code xs) s (cost xs s) (output xs s) := by
  induction xs generalizing s with
  | nil=>exact Does.skip _
  | cons x xs ih=>exact Does.seq (x.runs s ok.1) (ih _ ok.2)
end Paper7.CircuitLanguages.Preparation.Transfer
#print axioms Paper7.CircuitLanguages.Preparation.Transfer.executes

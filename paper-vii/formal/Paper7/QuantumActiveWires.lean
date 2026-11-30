import Paper7.QuantumNetworkContraction

/-! Separate the shared internal gates and already closed segments from
the last segment on each output. A wire outside the actual two-gate
support retains its given input bit for every edge assignment. -/
noncomputable section
namespace Paper7.QuantumNetwork
open QuantumCyclotomic QuantumGates QuantumSegments QuantumFrontier QuantumCircuit
open scoped BigOperators
def support:List (Gate n)→Finset (Fin n)
  | []=>∅
  | .single _ _::gs=>support gs
  | .double a b _ _::gs=>insert a (insert b (support gs))
theorem support_count (gs:List (Gate n)):(support gs).card≤2*stages gs:=by
  induction gs with
  | nil=>simp [support,stages]
  | cons g gs ih=>
    cases g with
    | single=>exact ih
    | double a b ne g=>
      have p:=Finset.card_insert_le a (insert b (support gs));have q:=Finset.card_insert_le b (support gs)
      simp only [support,stages];omega
def prepare:(gs:List (Gate n))→ℕ→Form n→List Tensor×Form n
  | [],_,F=>([],F)
  | .single a g::gs,r,F=>prepare gs r (push F a g)
  | .double a b _ g::gs,r,F=>
    let rest:=prepare gs (r+1) (reset F r a b)
    (.segment (F.start a) (.port (leftIn r)) (F.mat a) :: .segment (F.start b) (.port (rightIn r)) (F.mat b) ::
      .gate r g ::rest.1,rest.2)
theorem emitted (gs:List (Gate n)) (r:ℕ) (F:Form n) (y:Basis n):
    compile gs r F y=(prepare gs r F).1++finished (prepare gs r F).2 y:=by
  induction gs generalizing r F with
  | nil=>rfl
  | cons g gs ih=>cases g <;>simp only [compile,prepare,ih,List.cons_append]
theorem quiet (gs:List (Gate n)) (r:ℕ) (F:Form n) (j:Fin n) (out:j∉support gs):(prepare gs r F).2.start j=F.start j:=by
  induction gs generalizing r F with
  | nil=>rfl
  | cons g gs ih=>
    cases g with
    | single a g=>exact ih r (push F a g) out
    | double a b ne g=>
      simp [support] at out
      simpa [prepare,reset,set2,Function.update_of_ne out.1,Function.update_of_ne out.2.1] using ih (r+1) (reset F r a b) out.2.2
def prepared (gs:List (Gate n)) (x:Basis n):=prepare gs 0 (start x)
def wire (gs:List (Gate n)) (x:Basis n) (s:ℕ→Bool) (i:Fin n) (b:Bool):Word:=
  let F:=(prepared gs x).2;F.mat i b ((F.start i).read s)
theorem scalar (gs:List (Gate n)) (x:Basis n) (s:ℕ→Bool) (i:Fin n) (out:i∉support gs) (b:Bool):
    wire gs x s i b=(prepared gs x).2.mat i b (x i):=by
  unfold wire;dsimp only [prepared];rw [quiet _ _ _ _ out];rfl
theorem score_ends (gs:List (Gate n)) (x y:Basis n) (s:ℕ→Bool):
    score (compile gs 0 (start x) y) s=score (prepared gs x).1 s*∏i,value (wire gs x s i (y i)):=by
  rw [emitted];simp only [score,List.map_append,List.prod_append,finished,List.map_ofFn,List.prod_ofFn];rfl
def free (gs:List (Gate n)) (J:Finset (Fin n)):Finset (Fin n):=support gs\J
def wires (gs:List (Gate n)) (J:Finset (Fin n)):ℕ:=8*stages gs+2*(free gs J).card
theorem linear (gs:List (Gate n)) (J:Finset (Fin n)):wires gs J≤12*doubles gs:=by
  have p: (free gs J).card≤(support gs).card:=Finset.card_le_card Finset.sdiff_subset
  have q:=support_count gs;unfold wires;rw [←stages_eq];omega
#print axioms quiet
#print axioms linear
end Paper7.QuantumNetwork
end

import Paper7.QuadraticVerifierSelectedPaths
import Paper7.QuadraticVerifierPhysicalGateSpelling

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open SharedCircuit TruthCNF SelectedPolicy

def flags : {n : ℕ}→Program (Gate I) n→ℕ→Bool
  | _,.empty,_=>false
  | _,.push _ g,0=>nonlinearGate g
  | _,.push p _,i+1=>flags p i

def links : {n : ℕ}→Program (Gate I) n→ℕ→ℕ→Bool
  | _,.empty,_,_=>false
  | _,.push _ _,_,0=>false
  | n+1,.push _ g,0,j+1=>if h:j<n then feeds g ⟨j,h⟩ else false
  | _,.push p _,i+1,j+1=>links p i j

def demand (flag : ℕ→Bool) (edge : ℕ→ℕ→Bool) (d : ℕ→Bool):(i j : ℕ)→Bool
  | 0,j=>d j
  | i+1,j=>demand flag edge d i j || ((demand flag edge d i i || flag i) && edge i j)

def update (g : Gate I n) (d : ℕ→Bool) (j : ℕ):Bool:=
  d (j+1) || ((d 0 || nonlinearGate g) && (if h:j<n then feeds g ⟨j,h⟩ else false))

theorem shifted (p : Program (Gate I) n) (g : Gate I n) (d : ℕ→Bool) (i j : ℕ):
    demand (flags (.push p g)) (links (.push p g)) d (i+1) (j+1)=demand (flags p) (links p) (update g d) i j:=by
  induction i generalizing j with
  | zero=>rfl
  | succ i ih=>
    change (demand _ _ _ (i+1) (j+1) || ((demand _ _ _ (i+1) (i+1) || flags p i) && links p i j))=_
    rw [ih j,ih i];rfl

theorem chosen (p : Program (Gate I) n) (d : ℕ→Bool) (j : Fin n):
    (flags p j.val && demand (flags p) (links p) d j.val j.val)=choose p (fun k=>d k.val) j:=by
  induction p generalizing d with
  | empty=>exact j.elim0
  | @push n p g ih=>cases j using Fin.cases with
    | zero=>rfl
    | succ j=>
      change (flags p j.val && demand (flags (.push p g)) (links (.push p g)) d (j.val+1) (j.val+1))=choose p _ j
      rw [shifted,ih]
      apply congrFun (congrArg (choose p) _) j
      funext k;simp only [update,dif_pos k.isLt,propagate,Fin.val_succ];rfl

theorem zero_chosen (p : Program (Gate I) n) (j : Fin n):
    (flags p j.val && demand (flags p) (links p) (fun _=>false) j.val j.val)=cut p j:=chosen p (fun _=>false) j

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy.zero_chosen


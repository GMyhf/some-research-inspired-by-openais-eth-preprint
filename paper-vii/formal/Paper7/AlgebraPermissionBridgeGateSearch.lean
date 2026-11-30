import Paper7.AlgebraPermissionBridgeReindex
import Paper7.AlgebraPermissionBridgeGateNode

/-! Execute every local query of the recursive recognizer on the numbered
adjacency matrix. The bridge index and the side of each vertex are read
from actual boolean programs; the equality proofs are erased. -/
namespace Paper7.PermissionBridgeGateSearch
open Finset PermissionBridgeReach PermissionBridgeCycles PermissionBridgeLeaf PermissionBridgeFind PermissionBridgeQuery
  PermissionBridgeGateTables PermissionBridgeGateReach PermissionBridgeGateLeaf PermissionBridgeGateNode

variable {V:Type} [Fintype V] [LinearOrder V] (G:Graph V)

def matrix : Graph (Fin (Fintype.card V)):=fun i j=>G (numbers V i) (numbers V j)

theorem numbering (i j:V):matrix G ((numbers V).symm i) ((numbers V).symm j)=G i j:=by simp [matrix]

def classify (N:ℕ)(a d:V):Work (Option ℕ):=count N ((numbers V).symm a) ((numbers V).symm d) (matrix G)

theorem classified (N:ℕ)(a d:V)(fits:Fintype.card V≤N):(classify G N a d).answer=leaf G a d:=
  (count_correct _ _ _ fits).trans (PermissionBridgeReindex.leaf_ (numbers V).symm G (matrix G) (numbering G) a d)

def probe (i j:V):Bool:=
  result (flags none) (fun p =>matrix G p.1 p.2) ((numbers V).symm i) ((numbers V).symm j)

theorem probed (i j:V):probe G i j=isBridge G i j:=
  (flag_value (matrix G) none _ _).trans (PermissionBridgeReindex.bridge (numbers V).symm G (matrix G) (numbering G) i j)

def scan (test:V×V→Bool)(law:∀p,test p=isBridge G p.1 p.2):Option {p:V×V // isBridge G p.1 p.2=true}:=
  match h:(pairs V).find? test with
  | none=>none
  | some p=>some ⟨p,(law p) ▸ (List.find?_some h)⟩

theorem scan_eq (test:V×V→Bool)(law:∀p,test p=isBridge G p.1 p.2):scan G test law=find G:=by
  have eq:test=fun p=>isBridge G p.1 p.2:=funext law
  subst test;rfl

def search:=scan G (fun p=>probe G p.1 p.2) (fun p=>probed G p.1 p.2)

theorem searched:search G=find G:=scan_eq .. 

def maskSide (j k:V):Finset V:=
  let ix:=(numbers V).symm
  let R:=compute none (some (ix j,ix k)) (ix j)
  univ.filter (fun x=>output R (matrix G) (ix x))

theorem sideRead (j k:V):maskSide G j k=side G j k:=by
  ext x
  simp only [maskSide,mem_filter,mem_univ,true_and,PermissionBridgeGateReach.exact_]
  exact PermissionBridgeReindex.side_ (numbers V).symm G (matrix G) (numbering G) j k x

def orientFrom (a j k:V)(live:isBridge G j k=true)(T:Finset V)(rightSet:T=side G j k):Cut G a:=by
  have left:j∈T:=rightSet ▸ root _ _
  have right:k∉T:=by rw [rightSet];exact (show shadow G j k=true ∧ k∉side G j k from by simpa only [isBridge,Bool.and_eq_true,decide_eq_true_eq] using live).2
  if h:a∈T then
    refine ⟨T,⟨j,left⟩,⟨k,right⟩,h,?_⟩
    intro x hx y hy arc
    subst T;exact (cross_pair G j k hx hy arc).resolve_right (fun z=>right (z.1 ▸ hx))
  else
    refine ⟨Tᶜ,⟨k,mem_compl.mpr right⟩,⟨j,fun q=>mem_compl.mp q left⟩,mem_compl.mpr h,?_⟩
    intro x hx y hy arc
    have xx:x∉T:=mem_compl.mp hx
    have yy:y∈T:=by simpa only [mem_compl,not_not] using hy
    subst T
    have pair:=(cross_pair G j k yy xx ((PermissionBridgeFind.comm G x y) ▸ arc)).resolve_right (fun z=>right (z.1 ▸ yy))
    exact ⟨pair.2,pair.1⟩

def cut (a j k:V)(yes:isBridge G j k=true):Cut G a:=
  orientFrom G a j k yes (maskSide G j k) (sideRead G j k)

theorem oriented (a j k:V)(yes:isBridge G j k=true)(T:Finset V)(h:T=side G j k):
    orientFrom G a j k yes T h=orient G a j k yes:=by
  subst T
  unfold orientFrom orient
  by_cases on:a∈side G j k <;> simp only [on,dif_pos]

theorem cut_eq (a j k:V)(yes:isBridge G j k=true):cut G a j k yes=orient G a j k yes:=oriented ..

def searchBudget(n:ℕ):ℕ:=n^2*(n^2*(atMost n+6)+1)
def cutBudget(n:ℕ):ℕ:=n*(atMost n+1)+2*n^2+4*n+4

/-- Charge the full shared flag table even if the pair scan recomputes it for every probe. -/
theorem search_cost : (pairs V).length*((flags (n:=Fintype.card V) none).length+1)≤searchBudget (Fintype.card V):=by
  rw [length_pairs];exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (flags_size none) 1)

/-- One reachability program and one output bit per vertex. Copying both
induced adjacency arrays and testing their endpoints also fit. -/
theorem cut_cost (j k:V):
    Fintype.card V*((compute none (some ((numbers V).symm j,(numbers V).symm k)) ((numbers V).symm j)).length+1)
      +2*(Fintype.card V)^2+4*Fintype.card V+4≤cutBudget (Fintype.card V):=by
  unfold cutBudget
  gcongr
  exact gates .. 

#print axioms classified
#print axioms searched
#print axioms cut_eq
#print axioms cut_cost
end Paper7.PermissionBridgeGateSearch

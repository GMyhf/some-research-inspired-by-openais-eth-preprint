import Paper7.AlgebraPermissionCoreOrbit
import Paper7.HamiltonianReachCircuit

/-! A graph-only component computation by simultaneous expansion. After
at most the number of vertices its output is exactly directed reachability.
The same layers are implemented by the shared bounded-reachability DAG. -/
namespace Paper7.PermissionBridgeReach
open Finset

abbrev Graph (V:Type):=V→V→Bool
variable {V:Type} [Fintype V] [DecidableEq V] (G:Graph V)

def shadow (u v:V):Bool:=G u v || G v u

def delete (u v:V) (x y:V):Bool:=G x y && !(decide (x=u ∧ y=v))

def removePair (u v:V) (x y:V):Bool:=G x y && !(decide ((x=u ∧ y=v) ∨ (x=v ∧ y=u)))

def spread (S:Finset V):Finset V:=S∪univ.filter (fun y=>(S.filter (fun x=>G x y=true)).Nonempty)

def rows (a:V):ℕ→Finset V
  | 0=>{a}
  | n+1=>spread G (rows a n)

def component (a:V):Finset V:= rows G a (Fintype.card V)

theorem spread_iff (S:Finset V)(y:V):y∈spread G S ↔ y∈S ∨ ∃x∈S,G x y=true := by
  simp [spread,Finset.Nonempty]

theorem mono (a:V)(j:ℕ):rows G a j⊆rows G a (j+1):=fun _ hx=>(spread_iff G ..).mpr (Or.inl hx)

theorem increasing (a:V)(n:ℕ) (growth:rows G a n≠rows G a (n+1)):n+1≤(rows G a n).card:=by
  induction n with
  | zero=>simp [rows]
  | succ j ih=>
    have prev:rows G a j≠rows G a (j+1):=fun eq=>growth (congrArg (spread G) eq)
    have less:=card_lt_card ((mono G a j).ssubset_of_ne prev)
    have prior:=ih prev
    omega

theorem fixed (a:V):spread G (component G a)=component G a:=by
  apply Eq.symm
  by_contra ne
  have longer:=increasing G a (Fintype.card V) ne
  have small:=card_le_univ (component G a)
  change (rows G a (Fintype.card V)).card≤_ at small
  omega

theorem root (a:V):a∈component G a := by
  have base(n:ℕ):a∈rows G a n:=by induction n with | zero=>simp [rows] | succ j ih=>exact mono G a j ih
  exact base _

theorem closed (a:V){x y:V}(hx:x∈component G a)(edge:G x y=true):y∈component G a:=
  fixed G a ▸ (spread_iff G (component G a) y).mpr (Or.inr ⟨x,hx,edge⟩)

theorem exact_ (a v:V):v∈component G a ↔ Relation.ReflTransGen (fun x y=>G x y=true) a v:=by
  constructor
  · have reach(n:ℕ):∀z∈rows G a n,Relation.ReflTransGen (fun x y=>G x y=true) a z:=by
      induction n with
      | zero=>rintro z hz;have eq:z=a:=mem_singleton.mp hz;subst z;exact .refl
      | succ j ih=>
        intro z hz;rcases (spread_iff G _ _).mp hz with r|⟨x,hx,e⟩
        · exact ih _ r
        · exact (ih _ hx).tail e
    exact reach _ _
  · intro path;induction path with | refl=>exact root G a | tail _ edge ih=>exact closed G a ih edge

theorem separate (a:V){x y:V}(hx:x∈component (shadow G) a)(hy:y∉component (shadow G) a):
    G x y=false ∧ G y x=false := by
  have no:shadow G x y≠true:=fun e=>hy (closed _ _ hx e)
  cases e:G x y <;> cases f:G y x <;> simp_all [shadow]

variable {N:ℕ}

def incoming(v:Fin N):List (Fin N×Fin N):=List.ofFn (fun x=>(x,v))

theorem scan (g:Graph (Fin N)) (a v:Fin N) (n:ℕ):
    HamiltonianReach.reach Prod.fst incoming a (fun e=>g e.1 e.2) n v=true ↔ v∈rows g a n:=by
  induction n generalizing v with
  | zero=>simp [HamiltonianReach.reach,rows]
  | succ j ih=>
    rw [rows,spread_iff]
    simp [HamiltonianReach.reach,HamiltonianReach.rows,incoming,List.any_eq_true,ih]

theorem circuit (g:Graph (Fin N)) (a v:Fin N) :
    let B:=HamiltonianReachCircuit.compute Prod.fst incoming a N
    B.length=N+N*(7*N^2+5*N) ∧
    (B.body.run (TruthCNF.Gate.value (fun e=>g e.1 e.2)) (B.outputs v)=true ↔ v∈component g a) := by
  dsimp only
  constructor
  · rw [HamiltonianReachCircuit.compute_length];simp [incoming,pow_two]
  · rw [HamiltonianReachCircuit.compute_correct,scan];simp only [component,Fintype.card_fin]

#print axioms exact_
#print axioms separate
#print axioms circuit
end Paper7.PermissionBridgeReach

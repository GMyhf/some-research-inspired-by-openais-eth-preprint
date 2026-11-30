import Paper7.QuantumOneWayTrial
import Paper7.QuantumOriginalSampler

/-! Sampling from a single fair stream. The next output position starts
at the first bit not consumed by the previous dyadic trial. Finite
counts coincide with the independent-column calculation at every
depth bound, even though no unused column padding is read. -/
noncomputable section
namespace Paper7.QuantumOneWay
open QuantumSurd QuantumDyadic QuantumSampler Filter Topology
def continuation (f g:List Bool→Option (Bits n)) (d:Decision) (w:List Bool):Option (Bits (n+1)):=
  match d with
  | .zero=>(f w).map (fun y=>(false,y))
  | .one=>(g w).map (fun y=>(true,y))
  | .more=>none
def stream (cap:ℕ):{n:ℕ}→Tree n→List Bool→Option (Bits n)
  | _,.leaf _,_=>some ()
  | _,.split A B,w=>attempt (add (total A) (total B)) (total A)
    (continuation (stream cap A) (stream cap B)) 0 0 cap w
theorem mapped (p a:Pair) (f:Decision→List Bool→A) (g:A→B) (cap t j:ℕ) (w:List Bool):
    g (attempt p a f t j cap w)=attempt p a (fun d v=>g (f d v)) t j cap w:=by
  induction cap generalizing t j w with
  | zero=>rfl
  | succ cap ih=>cases h:cell p a t j <;>cases w <;>simp [attempt,h,ih]
def payoff (y:Bits n) (o:Option (Bits n)):ℝ:=if o=some y then 1 else 0
theorem label (u b:Bool) (y:Bits n) (o:Option (Bits n)):
    payoff (n:=n+1) (b,y) (o.map (fun r=>(u,r)))=if u=b then payoff y o else 0:=by
  cases o with
  | none=>simp [payoff]
  | some z=>
    have pair_:((u,z):Bits (n+1))=(b,y) ↔ u=b ∧ z=y:=Prod.mk.injEq .. ▸ Iff.rfl
    simp only [payoff,Option.map_some,Option.some.injEq,pair_]
    by_cases same:u=b <;>simp [same]
theorem weighted (p a:Pair) (t:ℕ) (d:Decision) (x:ℝ):
    avg t (fun w=>if walk p a 0 0 w=d then x else 0)=share p a t d*x:=by
  have count (ws:List (List Bool)):(ws.map (fun w=>if walk p a 0 0 w=d then x else 0)).sum=
      (((ws.map (walk p a 0 0)).filter (·==d)).length:ℝ)*x:=by
    induction ws with
    | nil=>simp
    | cons b ws ih=>by_cases h:walk p a 0 0 b=d <;>simp [h,ih,add_mul];ring
  unfold avg share hits;rw [count];ring
theorem exact (F:QuantumSampler.Tree n) (t k:ℕ) (room:n*t≤k) (y:Bits n):
    avg k (fun w=>payoff y (stream t F w))=massAt t F y:=by
  induction F generalizing k with
  | leaf x=>cases y;change avg k (fun _=>(1:ℝ))=1;exact constant _ _
  | @split n A B ih jh=>
    rcases y with ⟨b,y⟩
    let P:=add (total A) (total B);let D:=if b then Decision.one else Decision.zero
    let C:=if b then B else A
    let f:=continuation (stream t A) (stream t B)
    let g:=fun d:Decision=>if d=D then massAt t C y else 0
    have next_ (d:Decision) (k:ℕ) (h:n*t≤k):avg k (fun w=>payoff (n:=n+1) (b,y) (f d w))=g d:=by
      cases d with
      | zero=>
        change (avg k (fun w=>payoff (n:=n+1) (b,y) ((stream t A w).map (fun r=>(false,r)))))=_
        simp_rw [label];cases b
        · exact ih k h y
        · exact constant k 0
      | one=>
        change (avg k (fun w=>payoff (n:=n+1) (b,y) ((stream t B w).map (fun r=>(true,r)))))=_
        simp_rw [label];cases b
        · exact constant k 0
        · exact jh k h y
      | more=>cases b <;>exact constant k 0
    have joined:=factor P (total A) (fun d w=>payoff (n:=n+1) (b,y) (f d w)) g (n*t) next_ t 0 0 k (by rw [Nat.succ_mul] at room;omega)
    change avg k (fun w=>payoff (n:=n+1) (b,y) (attempt P (total A) f 0 0 t w))=_
    simp_rw [mapped];rw [joined]
    have value_:=weighted P (total A) t D (massAt t C y)
    cases b <;>exact value_
#print axioms exact
end Paper7.QuantumOneWay
end

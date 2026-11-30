import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! A finite fair-coin transition table has rational absorption
probabilities whenever each reachable state has a finite stopping path.
The proof derives invertibility of its rational transition equations. -/
namespace Paper7.QuantumFiniteAbsorption
abbrev Table (S:Type):=S→Bool→Bool⊕S
def advance (m:Table S) (q:Bool⊕S) (b:Bool):Bool⊕S:=q.elim Sum.inl (fun s=>m s b)
def run (m:Table S) (q:Bool⊕S) (w:List Bool):Bool⊕S:=w.foldl (advance m) q
def Live (m:Table S):Prop:=∀s,∃w b,run m (.inr s) w=.inl b
def read (v:S→R) (q:Bool⊕S) [Zero R]:R:=q.elim (fun _=>0) v
def eqn [Add R] [Zero R] (m:Table S) (v:S→R):Prop:=∀s,v s+v s=read v (m s false)+read v (m s true)
theorem nonpos [Fintype S] [Field R] [LinearOrder R] [IsStrictOrderedRing R] (m:Table S) (live:Live m) (v:S→R) (h:eqn m v) (s:S):v s≤0:=by
  classical
  by_contra hn;have initial:0<v s:=lt_of_not_ge hn;letI:Nonempty S:=⟨s⟩
  obtain ⟨t,max_⟩:=Finite.exists_max v
  have pos:0<v t:=initial.trans_le (max_ s)
  have cap (q:Bool⊕S):read v q≤v t:=by cases q with | inl b=>exact pos.le | inr u=>exact max_ u
  have step (q:Bool⊕S) (b:Bool) (hit:read v q=v t):read v (advance m q b)=v t:=by
    cases q with
    | inl b'=>exact False.elim (pos.ne' hit.symm)
    | inr u=>
      have e:=h u;change v u=v t at hit;rw [hit] at e
      have f:=cap (m u false);have g:=cap (m u true);cases b
      · change read v (m u false)=v t;linarith
      · change read v (m u true)=v t;linarith
  have walk (q:Bool⊕S) (w:List Bool) (hit:read v q=v t):read v (run m q w)=v t:=by
    induction w generalizing q with | nil=>exact hit | cons b bs ih=>exact ih (advance m q b) (step q b hit)
  obtain ⟨w,b,done⟩:=live t
  have impossible:=walk (.inr t) w rfl;rw [done] at impossible;exact pos.ne' impossible.symm
theorem zero_ [Fintype S] [Field R] [LinearOrder R] [IsStrictOrderedRing R] (m:Table S) (live:Live m) (v:S→R) (h:eqn m v):v=0:=by
  have minus (q:Bool⊕S):read (fun s=> -v s) q= -read v q:=by cases q <;>simp [read]
  have negH:eqn m (fun s=> -v s):=by intro s;rw [minus,minus];have e:=h s;linarith
  funext s;have lo:=nonpos m live (fun s=> -v s) negH s;have hi:=nonpos m live v h s
  change v s=0;linarith
def system (m:Table S):(S→ℚ)→ₗ[ℚ](S→ℚ) where
  toFun v:=fun s=>2*v s-read v (m s false)-read v (m s true)
  map_add' v w:=by
    have law (q:Bool⊕S):read (v+w) q=read v q+read w q:=by cases q <;>simp [read]
    funext s;change 2*(v s+w s)-_ -_= _+_;rw [law,law];ring
  map_smul' r v:=by
    have law (q:Bool⊕S):read (r • v) q=r*read v q:=by cases q <;>simp [read]
    funext s;change 2*(r*v s)-_ -_=r*_;rw [law,law];ring
def bill (q:Bool⊕S):ℚ:=q.elim (fun b=>if b then 1 else 0) (fun _=>0)
def bias (m:Table S) (s:S):ℚ:=bill (m s false)+bill (m s true)
theorem rational [Fintype S] (m:Table S) (live:Live m) (p:S→ℝ)
    (first:∀s,2*p s=read p (m s false)+read p (m s true)+(bias m s:ℝ)):
    ∃v:S→ℚ,∀s,p s=(v s:ℝ):=by
  have inject:Function.Injective (system m):=by
    rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'];intro q h
    apply zero_ m live q;intro s
    have eq:=congrFun h s;change 2*q s-read q (m s false)-read q (m s true)=0 at eq;linarith
  obtain ⟨v,hv⟩:=LinearMap.surjective_of_injective inject (bias m)
  refine ⟨v,?_⟩
  let z:=fun s=>p s-(v s:ℝ)
  have local_ (q:Bool⊕S):read z q=read p q-((read v q:ℚ):ℝ):=by cases q <;>simp [read,z]
  have null:=zero_ m live z (by
    intro s;rw [local_,local_];have eq:=congrFun hv s
    change 2*v s-read v (m s false)-read v (m s true)=bias m s at eq
    have cast: (2:ℝ)*v s-((read v (m s false):ℚ):ℝ)-((read v (m s true):ℚ):ℝ)=(bias m s:ℝ):=by exact_mod_cast eq
    dsimp only [z];linarith [first s])
  intro s;have eq:=congrFun null s;change p s-(v s:ℝ)=0 at eq;linarith
#print axioms rational
end Paper7.QuantumFiniteAbsorption

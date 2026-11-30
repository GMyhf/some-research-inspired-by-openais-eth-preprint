import Paper7.DegreeThreeCrossSeries
import Paper7.DegreeThreeCrossRungs

/-! The five nonintersecting exclusive-or connectors drawn in figure 8.
Their endpoints are literal signals in the graph with four doubled
crossbars, including both external real boundary edges. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Five
open Series
open scoped Classical
variable {L:Type}
def left (t:L):Fin 5→Labels L 4:=![keep 4 t,shade 4 0 false,shade 4 1 false,shade 4 2 false,shade 4 3 false]
def right (b:L):Fin 5→Labels L 4:=![shade 4 0 true,shade 4 1 true,shade 4 2 true,shade 4 3 true,keep 4 b]
def tag (L:Type):(k:ℕ)→Labels L k→Option Bool
  | 0,_=>none
  | k+1,u=>u.elim (tag L k) some
theorem apart (t b:L) (j:Fin 5):left t j≠right b j:=by
  intro eq
  have h:=congrArg (tag L 4) eq
  fin_cases j
  · change (none:Option Bool)=some true at h;cases h
  · change some false=some true at h;cases h
  · change some false=some true at h;cases h
  · change some false=some true at h;cases h
  · change some false=(none:Option Bool) at h;cases h
def pairs (t b:L):List (Wired.Pair (Labels L 4)):=List.ofFn (fun j=>⟨(left t j,right b j),apart t b j⟩)
def condition (top bottom:Bool) (up:Fin 4→Bool):Fin 5→Prop:=
  ![top≠up 0,(!up 0)≠up 1,(!up 1)≠up 2,(!up 2)≠up 3,(!up 3)≠bottom]
theorem all_conditions (top bottom:Bool) (up:Fin 4→Bool):
    (∀j,condition top bottom up j)↔links top bottom up:=by
  constructor
  · intro h;exact ⟨h 0,h 1,h 2,h 3,h 4⟩
  · rintro ⟨a,b,c,d,e⟩ j;fin_cases j <;>assumption

def bit {V E:Type} {G:Graph V E} (t:G.Tour) (e:E):Bool:=decide (t.Uses e)
theorem xor_ {V E:Type} (G:Graph V E) (t:G.Tour) (e f:E):
    XorGraph.Exclusive G e f t↔bit t e≠bit t f:=by
  unfold XorGraph.Exclusive bit
  by_cases a:t.Uses e <;>by_cases b:t.Uses f <;>simp [a,b]
theorem bit_eq {V E:Type} {G:Graph V E} (t:G.Tour) (e:E) (b:Bool) (yes:t.Uses e↔b=true):
    bit t e=b:=Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans yes)

variable (W:Wired L) (track:ℕ→L) (R:Result W track 4)
theorem old_bit (z:W.G.Tour×(Fin 4→Bool)) (l:L):
    bit (R.tours z) ((deck W track 4).signal (keep 4 l))=bit z.1 (W.signal l):=
  bit_eq _ _ _ ((R.old z l).trans decide_eq_true_iff.symm)
theorem shade_bit (z:W.G.Tour×(Fin 4→Bool)) (j:Fin 4) (b:Bool):
    bit (R.tours z) ((deck W track 4).signal (shade 4 j b))=(if b then z.2 j else !(z.2 j)):=by
  apply bit_eq
  rw [R.color]
  cases b <;>cases z.2 j <;>decide

theorem at_line (z:W.G.Tour×(Fin 4→Bool)) (t b:L) (j:Fin 5):
    XorGraph.Exclusive (deck W track 4).G ((deck W track 4).signal (left t j)) ((deck W track 4).signal (right b j)) (R.tours z) ↔
    condition (bit z.1 (W.signal t)) (bit z.1 (W.signal b)) z.2 j:=by
  rw [xor_]
  have cmp {u v x y:Bool} (hx:u=x) (hy:v=y):(u≠v)↔(x≠y):=by rw [hx,hy]
  fin_cases j
  · exact cmp (old_bit W track R z t) (shade_bit W track R z 0 true)
  · exact cmp (shade_bit W track R z 0 false) (shade_bit W track R z 1 true)
  · exact cmp (shade_bit W track R z 1 false) (shade_bit W track R z 2 true)
  · exact cmp (shade_bit W track R z 2 false) (shade_bit W track R z 3 true)
  · exact cmp (shade_bit W track R z 3 false) (old_bit W track R z b)

theorem characterized (z:W.G.Tour×(Fin 4→Bool)) (t b:L):
    (deck W track 4).Accepts (pairs t b) (R.tours z)↔
      bit z.1 (W.signal b)=(!(bit z.1 (W.signal t))) ∧ z.2=(fun _=> !(bit z.1 (W.signal t))):=by
  rw [←four_links,←all_conditions]
  constructor
  · intro h j
    exact (at_line W track R z t b j).mp (h _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
  · intro h q mem;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp mem
    exact (at_line W track R z t b j).mpr (h j)
end Paper7.DegreeThreeHamiltonian.PlaneCross.Five
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Five.characterized

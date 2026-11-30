import Paper7.AlgebraHermitePole
import Paper7.FinitePrecisionNativePackets

/-! The actual retained, nonzero nodes and their unequal multiplicities
on the source centered dyadic mesh. A real injection of all odd mesh
points proves the full interpolation degree inequality. -/

namespace Paper7.NativeMesh

open FinitePrecision NativePackets NativeCauchy NativePole Finset
open scoped BigOperators

abbrev Points (a u : ℕ) := {t : Word (a+1) // t≠origin a ∧ level (origin a) t<u}

def value {a u : ℕ} (t : Points a u) : ℚ := node (origin a) t.val

theorem distinct {a u : ℕ} : Function.Injective (value (a:=a) (u:=u)) := by
  intro x y he
  dsimp [value] at he
  have h : node (origin a) x.val=node (origin a) y.val := by exact_mod_cast he
  apply Subtype.ext; apply ZMod.val_injective; unfold node gap at h; omega

def count {a u : ℕ} (h : ℕ) (t : Points a u) := taper (origin a) h u t.val

def period (a : ℕ) : ℚ := (2:ℚ)^(a+1)

theorem period_ne (a : ℕ) : period a≠0 := by unfold period; positivity

private def oddWord (a : ℕ) (i : Fin (2^a)) : Word (a+1) := ((2*i.val+1:ℕ):Word (a+1))

private theorem oddWord_val (a : ℕ) (i : Fin (2^a)) : (oddWord a i).val=2*i.val+1 :=
  ZMod.val_natCast_of_lt (by rw [pow_succ]; have := i.isLt; omega)

private theorem origin_val (a : ℕ) : (origin a).val=2^a :=
  ZMod.val_natCast_of_lt (by rw [pow_succ]; have := Nat.two_pow_pos a; omega)

private theorem odd_gap {a : ℕ} (ha : 0<a) (i : Fin (2^a)) : Odd (gap (origin a) (oddWord a i)) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [gap,origin_val,oddWord_val]
  refine ⟨((2^b:ℕ):ℤ)-(i:ℤ)-1,?_⟩
  push_cast; rw [pow_succ]; ring

noncomputable def oddPoints {a u : ℕ} (ha : 0<a) (hu : 0<u) : Fin (2^a) ↪ Points a u where
  toFun i := ⟨oddWord a i,by
    refine ⟨?_,by rw [level_odd (odd_gap ha i)]; exact hu⟩
    intro e; have hh := odd_gap ha i; simp [e,gap] at hh⟩
  inj' i j he := by
    have hh := congrArg (fun p:Points a u=>p.val.val) he
    change (oddWord a i).val=(oddWord a j).val at hh
    simp only [oddWord_val] at hh; apply Fin.ext; omega

theorem budget {a u M h : ℕ} (ha : 0<a) (hu : 0<u) (hM : 0<M) (hh : 3*M≤h*u) :
    M*(2^(a+1)-1)<∑t:Points a u,count h t := by
  classical
  let ι := oddPoints ha hu
  have hc (i:Fin (2^a)) : count h (ι i)=h*u := by
    change h*(u-level (origin a) (oddWord a i))=h*u
    rw [level_odd (odd_gap ha i),Nat.sub_zero]
  have oddMass : (2^a)*(h*u)≤∑t:Points a u,count h t := by
    have hs := sum_le_sum_of_subset (f:=count h) (subset_univ (univ.map ι))
    rw [sum_map] at hs
    simpa only [hc,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using hs
  apply lt_of_lt_of_le _ oddMass
  have powPos := Nat.two_pow_pos a
  have big := Nat.mul_le_mul_left (2^a) hh
  rw [pow_succ]
  have le : 2^a*2-1 < 2^a*2 := by omega
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left le hM)
  nlinarith

def height (M u : ℕ) := (3*M+u-1)/u

theorem height_budget {M u : ℕ} (hu : 0<u) : 3*M≤height M u*u := by
  have hr := Nat.mod_lt (3*M+u-1) hu
  have he := Nat.mod_add_div (3*M+u-1) u
  rw [height,Nat.mul_comm ((3*M+u-1)/u) u]
  omega

#print axioms distinct
#print axioms oddPoints
#print axioms budget

end Paper7.NativeMesh

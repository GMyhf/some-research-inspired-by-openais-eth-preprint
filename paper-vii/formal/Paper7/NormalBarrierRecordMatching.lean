import Paper7.NormalBarrierRecordLaw
import Paper7.NormalBarrierMixedCuts

/-! Overlapping sound records on the true matching subbox. Each
rectangle must fix at least one good endpoint per edge. Its two
marginals charge the actual local lists on independent inputs. -/

noncomputable section
namespace Paper7.NormalBarrier.Records
open scoped BigOperators
open DNNF Crossing
variable {I J:Type} [Fintype I] [DecidableEq I] [Fintype J]

def good (x y:I→Bool) := ∀i,x i=true ∨ y i=true

theorem good_mass (p:ℝ) :
    mass (fun z:(I→Bool)×(I→Bool) => mu p z.1*mu p z.2) (fun z => good z.1 z.2)=(1-p^2)^Fintype.card I := by
  change mass _ (fun z:(I→Bool)×(I→Bool) => ∀i,z.1 i=true ∨ z.2 i=true)=_
  rw [pair_coordinates p (fun (_:I) a b => a=true ∨ b=true)]
  have one : (∑z:Bool×Bool,coin p z.1*coin p z.2*ind (z.1=true ∨ z.2=true))=1-p^2 := by
    simp [Fintype.sum_prod_type,coin,ind]; ring
  simp [one]

theorem safe_mass (p:ℝ) (hp:0≤p) (hp':p≤1) (U V:(I→Bool)→Prop)
    (safe:∀x y,U x→V y→good x y) : mass (mu p) U*mass (mu p) V≤(1-p)^Fintype.card I := by
  let s := forced U
  have l : mass (mu p) U≤coin p true^s.card :=
    (mass_mono (mu_nonneg hp hp') (fun x u i hi => mem_forced.mp hi x u)).trans_eq (fixed p s true)
  have r : mass (mu p) V≤coin p true^sᶜ.card := by
    apply (mass_mono (mu_nonneg hp hp') _).trans_eq (fixed p sᶜ true)
    intro y vy i hi
    have miss := Finset.mem_compl.mp hi
    by_contra no
    apply miss
    exact mem_forced.mpr (fun x ux => (safe x y ux vy i).resolve_right no)
  have both := mul_le_mul l r (mass_nonneg (mu_nonneg hp hp') _) (pow_nonneg (coin_nonneg hp hp' _) _)
  rwa [←pow_add,Finset.card_add_card_compl] at both

def active {A:Type*} (P:J→A→Prop) (x:A) : ℕ := by
  classical exact (Finset.univ.filter (fun j => P j x)).card

theorem marginal {A:Type*} [Fintype A] (w:A→ℝ) (P:J→A→Prop) :
    ∑j,mass w (P j)=∑x,w x*(active P x:ℝ) := by
  classical
  have number (x:A) : (active P x:ℝ)=∑j,ind (P j x) := by
    simp only [active,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ind]
  unfold mass
  rw [Finset.sum_comm]; simp only [number,Finset.mul_sum]

theorem sum_products (u v:J→ℝ) (H:ℝ) (hu:∀j,0≤u j) (hv:∀j,0≤v j) (small:∀j,u j*v j≤H) :
    ∑j,u j*v j≤Real.sqrt H*Real.sqrt ((∑j,u j)*(∑j,v j)) := by
  have term (j:J) : u j*v j≤Real.sqrt H*Real.sqrt (u j*v j) := by
    have h := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (small j)) (Real.sqrt_nonneg (u j*v j))
    simpa only [←sq,Real.sq_sqrt (mul_nonneg (hu j) (hv j))] using h
  calc
    _ ≤ ∑j,Real.sqrt H*Real.sqrt (u j*v j) := Finset.sum_le_sum (fun j _ => term j)
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Fourier.root_sum u v hu hv) (Real.sqrt_nonneg _)

set_option maxHeartbeats 900000 in
theorem overlap (U V:J→(I→Bool)→Prop) (faithful:∀x y,good x y↔∃j,U j x ∧ V j y) :
    (32/27:ℝ)^Fintype.card I≤(∑j,mass (mu (1/3)) (U j))*(∑j,mass (mu (1/3)) (V j)) := by
  let p := (1/3:ℝ)
  let k := Fintype.card I
  let u (j:J) := mass (mu p) (U j)
  let v (j:J) := mass (mu p) (V j)
  let W (z:(I→Bool)×(I→Bool)) := mu p z.1*mu p z.2
  have mu0 (x:I→Bool) : 0≤mu p x := mu_nonneg (by norm_num [p]) (by norm_num [p]) _
  have hcover := mass_cover (w := W) (P := fun z => good z.1 z.2) (Q := fun j z => U j z.1∧V j z.2)
    (fun z => mul_nonneg (mu0 _) (mu0 _)) (fun z => (faithful z.1 z.2).mp)
  have coverVal : (1-p^2)^k≤∑j,u j*v j := by
    calc
      _ = mass W (fun z => good z.1 z.2) := (good_mass (I := I) p).symm
      _ ≤ _ := hcover
      _ = _ := Finset.sum_congr rfl (fun j _ => pair_mass (mu p) (mu p) (U j) (V j))
  have sm (j:J) : u j*v j≤(1-p)^k := safe_mass p (by norm_num [p]) (by norm_num [p]) _ _
    (fun x y hx hy => (faithful x y).mpr ⟨j,hx,hy⟩)
  have hu (j:J) : 0≤u j := mass_nonneg mu0 _
  have hv (j:J) : 0≤v j := mass_nonneg mu0 _
  have h := coverVal.trans (sum_products u v _ hu hv sm)
  have left : 1-p^2=8/9 := by norm_num [p]
  have right : 1-p=2/3 := by norm_num [p]
  rw [left,right] at h
  change (8/9:ℝ)^k≤_ at h
  have sqh := pow_le_pow_left₀ (by positivity : 0≤(8/9:ℝ)^k) h 2
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (mul_nonneg (Finset.sum_nonneg (fun j _ => hu j)) (Finset.sum_nonneg (fun j _ => hv j)))] at sqh
  change (32/27:ℝ)^k≤(∑j,u j)*(∑j,v j)
  apply (le_of_mul_le_mul_left (a := (2/3:ℝ)^k) _ (by positivity))
  calc
    _ = ((8/9:ℝ)^k)^2 := by rw [←mul_pow,←pow_mul,pow_mul',show (2/3:ℝ)*(32/27)=(8/9)^2 by norm_num]
    _ ≤ _ := sqh

structure Lists {V:Type} [Fintype V] [DecidableEq V] (G:Graph V) (S:Finset V) (J:Type) where
  left : J→(S→Bool)→Prop
  right : J→(↥(Sᶜ:Finset V)→Bool)→Prop
  faithful : ∀z:V→Bool,G.pos z ↔ ∃j,left j (fun i => z i.val) ∧ right j (fun i => z i.val)

variable {V:Type} [Fintype V] [DecidableEq V] {G:Graph V} {S:Finset V}

def mleft (M:Matching G S) (x:M.edges→Bool) (a:S) := sideTable (fun i:M.edges => left i.val) x true a.val
def mright (M:Matching G S) (y:M.edges→Bool) (a:↥(Sᶜ:Finset V)) := sideTable (fun i:M.edges => right i.val) y true a.val

omit [Fintype J] in
theorem matched_lists (C:Lists G S J) (M:Matching G S) (x y:M.edges→Bool) :
    good x y ↔ ∃j,C.left j (mleft M x)∧C.right j (mright M y) := by
  have l : (fun a:S => M.box x y true a.val)=mleft M x := by funext i; simp [mleft,Matching.box,mix,i.property]
  have r : (fun a:↥(Sᶜ:Finset V) => M.box x y true a.val)=mright M y := by funext i; simp [mright,Matching.box,mix,Finset.mem_compl.mp i.property]
  exact ((M.cover_box x y).symm.trans (C.faithful _)).trans (by rw [l,r])

theorem matched_execution (C:Lists G S J) (M:Matching G S) :
    (32/27:ℝ)^M.edges.card≤
      (∑x,mu (1/3) x*(active (fun j x => C.left j (mleft M x)) x:ℝ))*
      (∑y,mu (1/3) y*(active (fun j y => C.right j (mright M y)) y:ℝ)) := by
  have h := overlap _ _ (matched_lists C M)
  simpa only [Fintype.card_coe,marginal] using h

end Paper7.NormalBarrier.Records

#print axioms Paper7.NormalBarrier.Records.matched_execution

import T2OuterDispatchGreedyTariff

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open NativeDfsControl.Exchange
open NativeDfsControl.Exchange.Controller

private theorem controller_fee_bound (x y : Word) (L T : Nat)
    (hx : x.length≤L) (hy : y.length≤L) :
    fee x y T ≤ 60*L+28*T+100 := by
  unfold fee callPrice sweepTime width
  simp only [List.length_cons,source_length]
  have w : max (2*(x.length+1)+1) (2*(y.length+1)+1)≤2*(L+1)+1 := by
    apply max_le <;> omega
  omega

private theorem controller_room_bound (x y : Word) (L W : Nat)
    (hx : x.length≤L) (hy : y.length≤L) :
    room x y W ≤ 32*L+16*W+50 := by
  unfold room sweepTime width
  simp only [List.length_cons,source_length]
  have w : max (2*(x.length+1)+1) (2*(y.length+1)+1)≤2*(L+1)+1 := by
    apply max_le <;> omega
  apply max_le <;> omega

theorem charged_spent_uniform (s : Nat → Word) (T : Nat → Nat) (n L B : Nat)
    (hs : ∀ i≤n,(s i).length≤L) (ht : ∀ i<n,T i≤B) :
    spent s T n ≤ n*(60*L+28*B+100) := by
  let K := 60*L+28*B+100
  change spent s T n≤n*K
  induction n with
  | zero => simp [spent]
  | succ n ih =>
    unfold spent
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,Nat.succ_mul]
    have p := ih (fun i h=>hs i (Nat.le_succ_of_le h))
      (fun i h=>ht i (Nat.lt_succ_of_lt h))
    change ((List.range n).map (fun j=>fee (s j) (s (j+1)) (T j))).sum≤n*K at p
    have q := controller_fee_bound (s n) (s (n+1)) L (T n)
      (hs n (Nat.le_succ _)) (hs (n+1) (Nat.le_refl _))
    have q' : fee (s n) (s (n+1)) (T n)≤K := by
      dsimp only [K]
      have b := ht n (Nat.lt_succ_self n)
      omega
    exact Nat.add_le_add p q'

private theorem fold_max_bound (xs : List Nat) (a M : Nat)
    (ha : a≤M) (h : ∀ x∈xs,x≤M) : xs.foldl max a≤M := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    apply ih (max a x)
    · exact max_le ha (h x (List.mem_cons_self ..))
    · exact fun u m=>h u (List.mem_cons_of_mem _ m)

theorem charged_space_uniform (s : Nat → Word) (W : Nat → Nat) (n L B : Nat)
    (hs : ∀ i≤n,(s i).length≤L) (hw : ∀ i<n,W i≤B) :
    spaceAt s W n ≤ 32*L+16*B+50 := by
  apply fold_max_bound _ 0 _ (Nat.zero_le _)
  intro a mem
  obtain ⟨j,m,rfl⟩ := List.mem_map.mp mem
  have hj := List.mem_range.mp m
  have v := controller_room_bound (s j) (s (j+1)) L (W j)
    (hs j hj.le) (hs (j+1) hj)
  have w := hw j hj
  omega

structure GreedyControllerUniform {k : Nat} (R : GreedyTariff) (s : GreedyPlan k)
    (L P : Nat) : Prop where
  state : ∀ j≤3*s.table.n,(s.cs j).encode.length≤L
  bank : ∀ j<3*s.table.n,∀ i≤s.limit,(GreedyTariff.body s j i).encode.length≤L
  adapter : ∀ j<3*s.table.n,∀ i<s.limit,R.trialAdapter s j i≤P
  prep : ∀ j<3*s.table.n,∀ i<s.limit,R.trialPrep s j i≤P
  retire : ∀ j<3*s.table.n,R.trialRetire s j≤P
  round : ∀ j<3*s.table.n,R.roundPrep s j≤P
  boot : R.boot s≤P
  final : R.finalPrep s≤P

def aggregateTime (n r L P T : Nat) : Nat :=
  let trial := 60*L+28*(P+(P+1+T))+100
  let round := P+(P+r*trial)
  P+(3*n)*(60*L+28*round+100)+1+(P+1+T)

def aggregateSpace (L P W : Nat) : Nat :=
  let trial := 32*L+16*(P+max P W)+50
  let round := P+max P trial
  max (max P (32*L+16*round+50)) (max P W)

/-- No number of visits enters the space bound, even when the actual
rank menu is superpolynomial. All time includes the final call. -/
theorem checked_greedy_uniform_cost {k : Nat} (R : GreedyTariff) (s : GreedyPlan k)
    (L P T W : Nat) (h : GreedyControllerUniform R s L P) :
    R.clock s (fun _ _=>T) T≤aggregateTime s.table.n s.limit L P T ∧
    R.room s (fun _ _=>W) W≤aggregateSpace L P W := by
  let bs := GreedyTariff.body s
  let triv := 60*L+28*(P+(P+1+T))+100
  let riv := P+(P+s.limit*triv)
  have hv : ∀ j<3*s.table.n, spent (fun i=>(bs j i).encode)
      (fun i=>R.trialPrep s j i+(R.trialAdapter s j i+1+T)) s.limit≤s.limit*triv := by
    intro j hj
    apply charged_spent_uniform _ _ _ L (P+(P+1+T)) (h.bank j hj)
    intro i hi
    exact Nat.add_le_add (h.prep j hj i hi)
      (Nat.add_le_add_right (Nat.add_le_add_right (h.adapter j hj i hi) 1) T)
  have hc : ∀ j<3*s.table.n, R.roundPrep s j+(R.trialRetire s j+
      spent (fun i=>(bs j i).encode)
        (fun i=>R.trialPrep s j i+(R.trialAdapter s j i+1+T)) s.limit)≤riv := by
    intro j hj
    exact Nat.add_le_add (h.round j hj) (Nat.add_le_add (h.retire j hj) (hv j hj))
  let trial := 32*L+16*(P+max P W)+50
  let round := P+max P trial
  have hs : ∀ j<3*s.table.n, spaceAt (fun i=>(bs j i).encode)
        (fun i=>R.trialPrep s j i+max (R.trialAdapter s j i) W) s.limit≤trial := by
    intro j hj
    apply charged_space_uniform _ _ _ L (P+max P W) (h.bank j hj)
    intro i hi
    exact Nat.add_le_add (h.prep j hj i hi) (max_le_max_right _ (h.adapter j hj i hi))
  have hr : ∀ j<3*s.table.n, R.roundPrep s j+max (R.trialRetire s j)
      (spaceAt (fun i=>(bs j i).encode)
        (fun i=>R.trialPrep s j i+max (R.trialAdapter s j i) W) s.limit)≤round := by
    intro j hj
    exact Nat.add_le_add (h.round j hj) (max_le_max (h.retire j hj) (hs j hj))
  constructor
  · have a := charged_spent_uniform (fun j=>(s.cs j).encode) _ (3*s.table.n) L riv h.state hc
    unfold GreedyTariff.clock aggregateTime
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h.boot a) 1)
      (Nat.add_le_add_right (Nat.add_le_add_right h.final 1) T)
  · have a := charged_space_uniform (fun j=>(s.cs j).encode) _ (3*s.table.n) L round h.state hr
    unfold GreedyTariff.room aggregateSpace
    exact max_le_max (max_le_max h.boot a) (max_le_max_right _ h.final)

#print axioms charged_spent_uniform
#print axioms charged_space_uniform
#print axioms checked_greedy_uniform_cost

open ETHSharpOuter.PhysicalGreedy
open SharpUpper.Canonical (pair_length)

private theorem request_le_encoded (a : Bank) : a.request.length≤a.encode.length := by
  have h (u v : Word) : (pair u v).length=2*u.length+1+v.length := pair_length u v
  simp only [Bank.request,Bank.encode,h]
  omega

def GreedyTariff.maxExponent (R : GreedyTariff) : Nat :=
  max (max (max R.f R.a) (max R.b R.c)) (max R.h R.e)

def GreedyTariff.maxCoefficient (R : GreedyTariff) : Nat :=
  R.J+R.A+R.B+R.C+R.K+R.V

def GreedyTariff.overhead (R : GreedyTariff) (L : Nat) : Nat :=
  R.maxCoefficient*(2*L+3)^R.maxExponent

/-- Every controller preparation is polynomial in measured retained bytes;
the only potentially long action is the charged callback itself. -/
theorem checked_greedy_serial_overhead {k : Nat} (R : GreedyTariff) (s : GreedyPlan k)
    (L : Nat) (hn : s.table.n≤L)
    (hs : ∀ j≤3*s.table.n,(s.cs j).encode.length≤L)
    (hb : ∀ j<3*s.table.n,∀ i≤s.limit,(GreedyTariff.body s j i).encode.length≤L) :
    GreedyControllerUniform R s L (R.overhead L) := by
  have feeBound (A a N : Nat) (ha : A≤R.maxCoefficient) (he : a≤R.maxExponent)
      (hN : N≤2*L+3) : A*N^a≤R.overhead L := by
    apply Nat.mul_le_mul ha
    exact (Nat.pow_le_pow_left hN a).trans (Nat.pow_le_pow_right (by omega) he)
  have cs (A : Nat) (ha : A=R.J ∨ A=R.A ∨ A=R.B ∨ A=R.C ∨ A=R.K ∨ A=R.V) :
      A≤R.maxCoefficient := by
    unfold GreedyTariff.maxCoefficient
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have aF : R.f≤R.maxExponent :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have aA : R.a≤R.maxExponent :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have aB : R.b≤R.maxExponent :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have aC : R.c≤R.maxExponent :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have aK : R.h≤R.maxExponent := (le_max_left _ _).trans (le_max_right _ _)
  have aV : R.e≤R.maxExponent := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨hs,hb,?_,?_,?_,?_,?_,?_⟩
  · intro j hj i hi
    have l := (request_le_encoded (GreedyTariff.body s j i)).trans (hb j hj i hi.le)
    apply feeBound R.J R.f _ (cs R.J (by simp)) aF
    omega
  · intro j hj i hi
    have l := hb j hj i hi.le
    apply feeBound R.A R.a _ (cs R.A (by simp)) aA
    simp only [List.length_cons]
    omega
  · intro j hj
    have a := hb j hj 0 (Nat.zero_le _)
    have b := hb j hj s.limit (Nat.le_refl _)
    apply feeBound R.B R.b _ (cs R.B (by simp)) aB
    omega
  · intro j hj
    have a := hs j hj.le
    have b := hb j hj s.limit (Nat.le_refl _)
    apply feeBound R.C R.c _ (cs R.C (by simp)) aC
    simp only [List.length_cons]
    omega
  · have a := hs 0 (Nat.zero_le _)
    have b := hs (3*s.table.n) (Nat.le_refl _)
    apply feeBound R.K R.h _ (cs R.K (by simp)) aK
    omega
  · have b := hs (3*s.table.n) (Nat.le_refl _)
    apply feeBound R.V R.e _ (cs R.V (by simp)) aV
    omega

#print axioms checked_greedy_serial_overhead

/-- Product cap for the clock, separating callbacks from byte work.
The extra "+1" factors cover all startup and terminal work. -/
theorem aggregate_time_product_bound (n r L P T : Nat) :
    aggregateTime n r L P T ≤ 30000*(n+1)*(L+P+1)*(r+1)*(T+1) := by
  let S := L+P+1
  let U := T+1
  let R := r+1
  have s0 : 0<S := by omega
  have n1 : 1≤S := s0
  have u1 : 1≤U := Nat.le_add_left _ _
  have r1 : 1≤R := Nat.le_add_left _ _
  have sU : S≤S*U := Nat.le_mul_of_pos_right _ u1
  have uS : U≤S*U := Nat.le_mul_of_pos_left _ s0
  have t : 60*L+28*(P+(P+1+T))+100≤250*(S*U) := by
    have hL : L≤S*U := (show L≤S by omega).trans sU
    have hP : P≤S*U := (show P≤S by omega).trans sU
    have hT : T+1≤S*U := uS
    have h1 : 1≤S*U := n1.trans sU
    omega
  let C := S*R*U
  have cbase : S*U≤C := by
    calc
      _ ≤ (S*U)*R := Nat.le_mul_of_pos_right _ r1
      _ = _ := by dsimp only [C]; ring
  have c0 : 1≤C := n1.trans (sU.trans cbase)
  have cy : r*(60*L+28*(P+(P+1+T))+100)≤250*C := by
    calc
      _ ≤ R*(250*(S*U)) := Nat.mul_le_mul (Nat.le_succ _) t
      _ = _ := by dsimp only [C]; ring
  have f : 60*L+28*(P+(P+r*(60*L+28*(P+(P+1+T))+100)))+100≤7216*C := by
    have a : L≤C := (show L≤S by omega).trans (sU.trans cbase)
    have b : P≤C := (show P≤S by omega).trans (sU.trans cbase)
    omega
  have h : (3*n)*(60*L+28*(P+(P+r*(60*L+28*(P+(P+1+T))+100)))+100)≤21648*(n*C) := by
    calc
      _ ≤ (3*n)*(7216*C) := Nat.mul_le_mul_left _ f
      _ = _ := by ring
  have e : P+1+(P+1+T)≤5*C := by
    have b : P≤C := (show P≤S by omega).trans (sU.trans cbase)
    have p : T+1≤C := uS.trans cbase
    omega
  have k : 21648*(n*C)+5*C≤30000*((n+1)*C) := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]
    omega
  calc
    _ ≤ 21648*(n*C)+5*C := by
      dsimp [aggregateTime]
      omega
    _ ≤ _ := by
      apply k.trans
      apply le_of_eq
      dsimp only [C,S,R,U]
      ring

theorem aggregate_space_linear_bound (L P W : Nat) :
    aggregateSpace L P W≤2048*(L+P+W+1) := by
  have a : max P W≤P+W := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have b : max P (32*L+16*(P+max P W)+50)≤32*L+32*P+16*W+50 := by
    apply max_le <;> omega
  have c : max P (32*L+16*(P+max P (32*L+16*(P+max P W)+50))+50)
        ≤544*L+528*P+256*W+850 := by
    apply max_le <;> omega
  unfold aggregateSpace
  apply max_le <;> omega

#print axioms aggregate_time_product_bound
#print axioms aggregate_space_linear_bound
end SharpETH.GeneralSender.ClauseBank
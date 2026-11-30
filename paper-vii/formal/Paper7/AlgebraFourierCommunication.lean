import Paper7.AlgebraFourierCharacter
import Paper7.AlgebraFourierCost
import Paper7.AlgebraFourierCoins

/-! The full interactive lower bound for the distributed digit of the
parsimonious integer count. The most general statement admits arbitrary
measurable random tapes. -/

namespace Paper7.DistributedBit

open FourierGroup FourierProtocol
open scoped BigOperators

def TwoParty {r P : ℕ} := Tree (Words r P) (Words r P)

theorem visible_minimum {r j : ℕ} (s : Fin r→ℕ) (h : 0<length s j) :
    ∃a,a≤j ∧ (∀i,a≤s i) ∧ ∃i,s i=a := by
  obtain ⟨i,_,hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => Nat.zero_le (j+1-s i))).mp h
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ s ⟨i,Finset.mem_univ i⟩
  exact ⟨s k,by have := hk i (Finset.mem_univ i); omega,fun t => hk t (Finset.mem_univ t),k,rfl⟩

def toInteractive {X Y : Type*} : OneWay X Y→Tree X Y
  | .leaf b => .leaf b
  | .fork a t s => .alice a (toInteractive s) (toInteractive t)

theorem interactive_upper {r P j : ℕ} (s : Fin r→ℕ) (hj : j<P) :
    ∃t : TwoParty (r:=r) (P:=P), t.depth≤length s j ∧ ∀u v,t.eval u v=answer s j u v := by
  obtain ⟨t,hd,he⟩ := (one_way_optimum s hj).1
  have hh {X Y : Type} (t : OneWay X Y) : (toInteractive t).depth=t.depth := by
    induction t <;> simp [toInteractive,Tree.depth,OneWay.depth,max_comm, *]
  have hv {X Y : Type} (t : OneWay X Y) (u : X) (v : Y) :
      (toInteractive t).eval u v=t.eval u v := by
    induction t with
    | leaf b => rfl
    | fork a z o iz io => rw [OneWay.fork_eval]; cases h : a u <;> simp [toInteractive,Tree.eval,h,iz,io]
  exact ⟨toInteractive t,hh t ▸ hd,fun u v => (hv _ _ _).trans (he _ _)⟩

theorem interactive_power {r P j a C : ℕ} (s : Fin r→ℕ) (hj : j<P) (ha : a≤j)
    (hb : ∀i,a≤s i) (hx : ∃i,s i=a) {Ω : Type*} [Fintype Ω]
    (ρ : Ω→ℝ) (hρ : ∀o,0≤ρ o) (htot : ∑o,ρ o=1)
    (p : Ω→TwoParty (r:=r) (P:=P)) (hC : ∀o,(p o).depth≤C) (ε : ℝ) (hε : ε<1/2)
    (herr : ∀u v,∑o,(if (p o).eval u v≠answer s j u v then ρ o else 0)≤ε) :
    (2:ℝ)^(length s j)*eta (Finset.univ.filter (fun i => s i=a)).card*
      ((1-2*ε)*FourierSine.mean (2^(j-a)))^2≤2^C := by
  classical
  let k := j-a
  let l := widths s j
  let G := Group l
  let A := goodRows (k+1) l
  let N : ℝ := Fintype.card G
  let c := FourierSine.mean (2^k)
  let h : ∀i,l i≤k+1 := width_le hb
  let w (u v : G) := FourierSine.sample (2^k) (phase h u v).val
  let f (u v : G) := answer s j (raw s hj u) (raw s hj v)
  let t (o : Ω) := (p o).restrict (raw s hj) (raw s hj)
  have hlen : (∑i,l i)=length s j := rfl
  have hmc : multiplicity (k+1) l=(Finset.univ.filter (fun i => s i=a)).card := largest_mult ha hb
  have hmp : 0<multiplicity (k+1) l := by
    rw [hmc]; obtain ⟨i,hi⟩ := hx
    exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have hag : (A.card:ℝ)=(2:ℝ)^(length s j)*eta (multiplicity (k+1) l) := by
    simpa only [A,hlen] using real_good_card k l
  have hA : 0<(A.card:ℝ) := by
    rw [hag]; exact mul_pos (by positivity) (by linarith [eta_half hmp])
  have hN : 0<N := by dsimp [N,G]; rw [group_card]; positivity
  have hc : 0<c := lt_of_lt_of_le (by positivity) (FourierSine.mean_lower (Nat.two_pow_pos k))
  have hmass : (∑u∈A,∑v∈Finset.univ,|w u v|)=(A.card:ℝ)*(N*c) := by
    calc
      _ = ∑_u∈A,N*c := Finset.sum_congr rfl (fun u hu => row_mass h u ((mem_goodRows _ _ _).mp hu))
      _ = _ := by simp
  have hout := public_coin_bound ρ hρ htot t C (by simpa [t] using hC) f ε w A Finset.univ N hN.le
    (real_rectangle h) (fun u _ v _ => raw_good_sign hj ha hb u v)
    (fun u _ v _ => by simpa [t,f] using herr (raw s hj u) (raw s hj v))
  rw [hmass,Finset.card_univ] at hout
  have he := remove_mass hA hN hc.le hε hout
  rw [hag,hmc] at he
  exact he

theorem randomized_lower {r P j a C : ℕ} (s : Fin r→ℕ) (hj : j<P) (ha : a≤j)
    (hb : ∀i,a≤s i) (hx : ∃i,s i=a) {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (p : Ω→TwoParty (r:=r) (P:=P)) (hm : ∀u v,MeasurableSet {o | (p o).eval u v=true})
    (hC : ∀o,(p o).depth≤C) (ε : ℝ) (hε : ε<1/2)
    (herr : ∀u v,μ.real {o | (p o).eval u v≠answer s j u v}≤ε) :
    (length s j:ℝ)+Real.logb 2 (eta (Finset.univ.filter (fun i => s i=a)).card)+
      2*Real.logb 2 ((1-2*ε)*FourierSine.mean (2^(j-a)))≤C ∧
    (ε=1/3 → length s j≤C+5) := by
  classical
  obtain ⟨ρ,t,hρ,ht,hd,he⟩ := FourierProtocol.aggregate μ p hm C hC
  have hpower := interactive_power s hj ha hb hx ρ hρ ht t hd ε hε
    (fun u v => (he u v _).trans_le (herr u v))
  obtain ⟨i,hi⟩ := hx
  have hn : 0<(Finset.univ.filter (fun i => s i=a)).card :=
    Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have hbnd := FourierSine.mean_lower (Nat.two_pow_pos (j-a))
  exact ⟨logarithmic hn hε (lt_of_lt_of_le (by positivity) hbnd) hpower,
    fun h => within_five hn hbnd (h ▸ hpower)⟩

#print axioms visible_minimum
#print axioms interactive_upper
#print axioms interactive_power
#print axioms randomized_lower

end Paper7.DistributedBit

import Paper7.WordMultiTapePublicTests
import Paper7.WordMemoryPublicSortGrid
import Mathlib.Data.Nat.Factors

/-! The public printer tests dyadic widths by a finite odd-divisor
scan. Neither exponentiation nor divisibility is an atomic head step. -/
namespace Paper7.WordSimulation.Bitonic.PublicTrace
open MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public

def dyadic (h : ℕ):Prop:=h=slots h.log2
instance (h : ℕ):Decidable (dyadic h):=inferInstanceAs (Decidable (h=slots h.log2))
theorem dyadic_slots (d : ℕ):dyadic (slots d):=by simp [dyadic,slots_pow,Nat.log2_two_pow]
theorem power_iff (h : ℕ):dyadic h↔∃d,h=slots d:=⟨fun eq=>⟨_,eq⟩,by rintro ⟨d,rfl⟩;exact dyadic_slots d⟩
theorem separated {p q : ℕ} (lt:p<q):2*slots p≤slots q:=by
  rw [slots_pow,slots_pow,show 2*2^p=2^(p+1) by rw [pow_succ,Nat.mul_comm]]
  exact Nat.pow_le_pow_right (by decide) lt

theorem unique_scale {q x y : ℕ} (dx:dyadic x) (dy:dyadic y) (lx:q≤x) (ux:x<2*q) (ly:q≤y) (uy:y<2*q):x=y:=by
  obtain ⟨a,rfl⟩:=(power_iff _).mp dx;obtain ⟨b,rfl⟩:=(power_iff _).mp dy
  rcases lt_trichotomy a b with low|rfl|high
  · have:=separated low;omega
  · rfl
  · have:=separated high;omega

def oddFactor (u : Term k):Term k:=((u.plus (.constant 1)).times (.constant 2)).plus (.constant 1)
def dyadicTest (x : Term k):Test k:=
  .both (.neg (.eq x (.constant 0))) (.neg (.some_ x (divides (oddFactor index) x.up)))

theorem arithmetic_test (h : ℕ):
    h≠0 ∧ ¬(∃u<h,(u+1)*2+1∣h)↔dyadic h:=by
  constructor
  · rintro ⟨nonzero,none⟩
    rcases h.eq_two_pow_or_exists_odd_prime_and_dvd with ⟨d,e⟩|⟨p,prime,dvd,u,odd⟩
    · exact (power_iff _).mpr ⟨d,by simpa only [slots_pow] using e⟩
    · have primeGe:=prime.two_le
      have bounded:=Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) dvd
      exact False.elim (none ⟨u-1,by omega,by rwa [show (u-1+1)*2+1=p by omega]⟩)
  · intro d;obtain ⟨j,rfl⟩:=(power_iff _).mp d
    refine ⟨(slots_pos _).ne',?_⟩
    rintro ⟨u,_,divide⟩;rw [slots_pow] at divide
    obtain ⟨i,_,eq⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp divide
    cases i with
    | zero=>simp only [pow_zero] at eq;omega
    | succ i=>rw [pow_succ] at eq;omega

theorem tested_width (x : Term k) (v : Fin k→ℕ):(dyadicTest x).holds v↔dyadic (x.eval v):=by
  simp only [dyadicTest,Test.holds,divided,oddFactor,Term.plus,Term.eval,Bin.eval,Term.times_value,index_value,Term.lifted]
  exact arithmetic_test _

def dyads (n : ℕ):=(List.range n).filter (fun i=>decide (dyadic i))

theorem dyads_slots (k : ℕ):dyads (slots k)=(List.range k).map slots:=by
  induction k with
  | zero=>decide
  | succ k ih=>
    let h:=slots k
    have only (i : ℕ) (small:i<h):dyadic (h+i)↔i=0:=by
      constructor
      · intro dh
        have id_:=unique_scale (q:=h) dh (dyadic_slots k) (by omega) (by omega) le_rfl (by have:=slots_pos k;change h<2*h;omega)
        omega
      · rintro rfl;simpa only [Nat.add_zero] using dyadic_slots k
    have high:((List.range h).map (h+·)).filter (fun i=>decide (dyadic i))=[h]:=by
      have pos:0<h:=slots_pos k
      obtain ⟨l,hl⟩:=Nat.exists_eq_succ_of_ne_zero pos.ne'
      rw [hl,List.range_succ_eq_map,List.map_cons,List.filter_cons_of_pos]
      · rw [List.cons_inj_right];apply List.filter_eq_nil_iff.mpr;intro i hi
        obtain ⟨j,mem,rfl⟩:=List.mem_map.mp hi;obtain ⟨z,hz,rfl⟩:=List.mem_map.mp mem
        have dz:¬dyadic (h+(z+1)):=fun e=>Nat.succ_ne_zero z ((only (z+1) (by have:=List.mem_range.mp hz;omega)).mp e)
        rw [hl] at dz;simpa using dz
      · have ds:dyadic h:=dyadic_slots k
        rw [hl] at ds;simpa using ds
    rw [dyads,slots,List.range_add,List.filter_append]
    change dyads (slots k)++_=_
    rw [ih,high,List.range_succ,List.map_append];rfl

end Paper7.WordSimulation.Bitonic.PublicTrace
#print axioms Paper7.WordSimulation.Bitonic.PublicTrace.tested_width
#print axioms Paper7.WordSimulation.Bitonic.PublicTrace.dyads_slots

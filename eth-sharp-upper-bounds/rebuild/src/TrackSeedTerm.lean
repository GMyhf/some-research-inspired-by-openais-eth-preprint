import TrackBinomial
import TrackPower
import TrackSeedDirect
import CanonicalLiteralPrints

namespace SharpETH.Compact.ActualTrack
open Paper7 NativeBinary
open NativeDfsControl.Files
open SharpUpper.Canonical.Physical.CPCursor (parityScan parity_sem Scan)

theorem zero_word {α : Type} {src : α → W} {p : α → Nat}
    (w : Prints src (fun a=>tally (p a))) :
    Prints src (fun a=>encode (p a) (0:Coeff (p a))) := by
  apply (w.then_ (substitute _ (fun _=>[false]))).congr
  intro a
  have z : encode (p a) (0:Coeff (p a)) = BitStream.low (p a) 0 [] := by
    simpa only [Nat.cast_zero] using encode_cast (p a) 0
  rw [z,low_zero]
  simp [← List.map_eq_flatMap,tally]

theorem diff {α : Type} {src : α → W} {x y : α → Nat}
    (xx : Prints src (fun a=>tally (x a))) (yy : Prints src (fun a=>tally (y a))) :
    Prints src (fun a=>tally (x a-y a)) :=
  ((xx.both yy).then_ (difference (fun a=>tally (x a)) (fun a=>tally (y a)))).congr
    (fun a=>by simp [tally])

structure SeedPoint where
  p : Nat
  d : Nat
  k : Nat
  i : Nat

def SeedPoint.file (s : SeedPoint) : W :=
  pair (pair (tally s.p) (pair (tally s.d) (tally s.k))) (tally s.i)

def SeedPoint.term (s : SeedPoint) : Coeff s.p :=
  ((-1:Coeff s.p)^s.i*((s.d+1).choose s.i : Coeff s.p)) *
  (if s.k-s.i≤s.d then ((s.d+(s.k-s.i)).choose (s.k-s.i) : Coeff s.p) else 0)

theorem prints_seed_term :
    Prints SeedPoint.file (fun s=>encode s.p s.term) := by
  let src := copy SeedPoint.file
  let p := src.first.first
  let d := src.first.second.first
  let k := src.first.second.second
  let i := src.second
  let j := diff k i
  let d1 := d.successor
  have zero := zero_word p
  have L1 := diff d1 i
  have O1 := diff i d1
  have coeff₁ := (p.both (i.both L1)).then_ (prints_binom.reindex
    (fun a : SeedPoint => BinomJob.mk a.p a.i (a.d+1-a.i)))
  have coeff₁' : Prints SeedPoint.file
      (fun a=>encode a.p ((a.d+1).choose a.i : Coeff a.p)) := by
    apply (O1.ifEmpty coeff₁ zero).congr
    intro a
    by_cases c : a.i≤a.d+1
    · have e : a.i+(a.d+1-a.i)=a.d+1 := by omega
      have h : a.i-(a.d+1)=0 := by omega
      change (if (tally (a.i-(a.d+1))).length=0 then
        encode a.p ((a.i+(a.d+1-a.i)).choose a.i : Coeff a.p) else _) = _
      simp [tally,h,e]
    · have e : (a.d+1).choose a.i = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h : a.i-(a.d+1) ≠ 0 := by omega
      change (if (tally (a.i-(a.d+1))).length=0 then
        encode a.p ((a.i+(a.d+1-a.i)).choose a.i : Coeff a.p) else _) = _
      simp [tally,h,e]
  have coeff₂ := (p.both (j.both d)).then_ (prints_binom.reindex
    (fun a : SeedPoint => BinomJob.mk a.p (a.k-a.i) a.d))
  have coeff₂' : Prints SeedPoint.file
      (fun a=>encode a.p (if a.k-a.i≤a.d then ((a.d+(a.k-a.i)).choose (a.k-a.i) : Coeff a.p) else 0)) := by
    apply ((diff j d).ifEmpty coeff₂ zero).congr
    intro a
    change (if (tally (a.k-a.i-a.d)).length=0 then
      encode a.p (((a.k-a.i)+a.d).choose (a.k-a.i) : Coeff a.p) else _) = _
    by_cases h : a.k-a.i≤a.d
    · have hh : a.k-a.i-a.d=0 := by omega
      simp [tally,hh,h,Nat.add_comm]
    · have hh : a.k-a.i-a.d≠0 := by omega
      simp [tally,hh,h]
  have odds : Prints SeedPoint.file (fun a=>[decide (a.i%2=1)]) :=
    (i.append (constant SeedPoint.file [false])).then_
      ((parityScan.prints.reindex (fun a : SeedPoint=>SharpUpper.Canonical.unary a.i)).congr
        (fun a=>parity_sem a.i))
  have one := prints_one p
  have neg := subtract p zero one
  have sign : Prints SeedPoint.file (fun a=>encode a.p ((-1:Coeff a.p)^a.i)) := by
    apply (NativeDfsLeaf.MaskFile.choose odds neg one).congr
    intro a
    have H := neg_one_pow_eq_pow_mod_two (R:=Coeff a.p) a.i
    change (if decide (a.i%2=1) then encode a.p (0-1) else encode a.p 1) = _
    rw [H]
    have n : a.i%2=0 ∨ a.i%2=1 := by omega
    rcases n with eq | eq <;> simp [eq]
  exact operation true p (operation true p sign coeff₁') coeff₂'

#print axioms diff
#print axioms zero_word
#print axioms prints_seed_term
end SharpETH.Compact.ActualTrack

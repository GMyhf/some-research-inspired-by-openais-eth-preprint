import Paper7.CircuitLanguageDecoderSession

/-! Closure of the original paired-input NP verifier model under
arbitrary polynomial-time binary transductions. The decoded output
length is derived from the physical transition clock. -/
namespace Paper7.CircuitLanguages.Preparation.Decoder
open Relativized Counter WordSimulation.MultiTape ReductionLanguages

theorem Reader.poly (U : Reader) : PolyBound U.time ∧ PolyBound U.room := by
  have t:PolyBound U.time:=(PolyBound.constant U.coeff).mul ((PolyBound.identity.add (PolyBound.constant 1)).pow _)
  exact ⟨t,PolyBound.identity.add t⟩

theorem width_poly (U : Reader) (c p : ℕ) : PolyBound (fun n=>count c p (U.room n)) :=
  (PolyBound.constant c).mul ((U.poly.2.add (PolyBound.constant 1)).pow p)

theorem total_poly (U : Reader) (c p : ℕ) (V : Verifier) : PolyBound (totalPrice U c p V) := by
  have id_:=PolyBound.identity
  have t:=U.poly.1
  have r:=U.poly.2
  have w:=width_poly U c p
  have v:=((r.add (PolyBound.constant 1)).pow p)
  have a:PolyBound (fun n=>order p (U.room n)):=
    ((PolyBound.constant (p+1)).mul (((PolyBound.constant 10).mul (r.add (PolyBound.constant 1))).add (PolyBound.constant 6))).mul v
  have l : PolyBound (fun n=>lengthFee c p (U.room n)) := by
    unfold lengthFee WitnessLength.seedCost
    repeat' first | assumption | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul
  have clip_ : PolyBound (fun n=>clipLimit c p (U.room n) n) := by
    unfold clipLimit
    repeat' first | assumption | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul
  have b : PolyBound (fun n=>fileSize c p (U.room n)):=(((PolyBound.constant 2).mul r).add (PolyBound.constant 1)).add w
  have head : PolyBound (headerFee U) := by
    unfold headerFee PairMedia.fee
    repeat' first | assumption | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul
  have pre : PolyBound (prepPrice U c p):=(head.add (PolyBound.constant 1)).add ((clip_.add b).add (PolyBound.constant 4))
  have ver : PolyBound (verPrice U c p V):=(pre.add (PolyBound.constant 1)).add
    ((PolyBound.constant V.coefficient).mul ((b.add (PolyBound.constant 1)).pow V.degree))
  have src:=((PolyBound.constant 2).mul id_).add (PolyBound.constant 1)
  exact ((((((PolyBound.constant 4).mul id_).add (PolyBound.constant 5)).add src).add (PolyBound.constant 4)).add
    (PolyBound.constant 1)).add (ver.comp src)

theorem complete (U : Reader) (L : Language) (mem : NP L) : NP (fun q=>L (U.value q)) := by
  obtain ⟨V,c,p,member⟩:=mem
  obtain ⟨a,d,limit⟩:=total_poly U c p V
  obtain ⟨C,e,width⟩:=width_poly U c p
  let D:=totalDevice U c p V
  have runtime : HaltsWithin D (fun n=>a*(n+1)^d) := by
    intro x
    obtain ⟨q,y,raw⟩:=Normalizer.typed (Fields.bits x)
    obtain ⟨t,lt,done,_⟩:=ordinary U c p V x q y raw
    exact ⟨t,lt.trans (limit _),done⟩
  refine ⟨⟨D,a,d,runtime⟩,C,e,?_⟩
  intro x
  let q:=Fields.bits x
  let src:=U.value x
  let m:=c*(src.1+1)^p
  let W:=C*(x.1+1)^e
  have qs : q.length=x.1:=List.length_ofFn
  have repr : U.word q=Fields.bits src:=by simp only [Reader.word,q,Fields.word_bits,src]
  have bound : src.1≤U.room x.1 :=by have z:=U.word_le q;rw [repr,qs] at z;simpa only [Fields.bits,List.length_ofFn] using z
  have fits : m≤W:=(Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right bound 1) p)).trans (width _)
  have physical (v : Fin W→Bool) : Accepts D (pair x v)↔Accepts V.decider (pair src (fun j : Fin m=>v (Fin.castLE fits j))) := by
    let y:=List.ofFn v
    let pad:=List.replicate ((Tagged.pairWord q y).length+1) false
    have norm : Normalizer.norm (Fields.bits (pair x v))=Tagged.pairWord q (y++pad) := by
      rw [ShortWitness.original_pair];exact Normalizer.pair q y
    obtain ⟨t,_,stop,eq⟩:=ordinary U c p V (pair x v) q (y++pad) norm
    have pc : Accepts D (pair x v)↔(run D.machine (D.initial (pair x v)) t).register D.accept=true := by
      constructor
      · rintro ⟨u,done,ok⟩;rw [terminal_equal D _ t u stop done];exact ok
      · exact fun ok=>⟨t,stop,ok⟩
    apply pc.trans (eq.trans ?_)
    rw [result,repr,show (Fields.bits src).length=src.1 from List.length_ofFn]
    rw [show WitnessSlice.digits (y++pad) (c*(src.1+1)^p)=_ from ShortWitness.sampled v pad m fits,
      ShortWitness.pair_data,Fields.word_bits]
  apply (member src).trans
  constructor
  · rintro ⟨v,ok⟩
    obtain ⟨z,whole⟩:=ShortWitness.padded fits v
    exact ⟨z,(physical z).mpr (whole ▸ ok)⟩
  · rintro ⟨v,ok⟩
    exact ⟨_,(physical v).mp ok⟩

end Paper7.CircuitLanguages.Preparation.Decoder
#print axioms Paper7.CircuitLanguages.Preparation.Decoder.complete

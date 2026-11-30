import Paper7.FourCloneMomentFactorOfTwo

/-! Genuine native row choices and source powers of one packet are
combined before summing unsupported equality bits. This lets each
selected target occurrence pay for the very same source exponent. -/
noncomputable section
namespace Paper7.FourCloneMoment.Cube
open NativePackets NativeTiles NativePacketSum FiniteTiles ModeLabels SelectedRows SelectedPacket
open scoped BigOperators
variable {I R:Type} [Fintype I] [DecidableEq I] [CommRing R]
variable {J Z:Type} [Fintype J] [Fintype Z] [DecidableEq Z]

omit [Fintype I] [DecidableEq I] in
theorem paid (β:Z→₀ℕ) (v:J→(I→Bool)→R) (c:J→Z→R) (mu:Z→(I→Bool)→R)
    (row:∀j,Represented (v j)) (every:∀j t,(2:R)∣c j t) (source_:∀t,Represented (fun x=>2*mu t x)):
    Represented (fun x=>ModeChoices.coefficient β (fun j=>v j x) c*∏t,mu t x^(β t)):=by
  obtain ⟨f,uf,values⟩:=targets β v c row every
  have measured:=product (fun t x=>(2*mu t x)^(β t)) (fun t=>power (source_ t) _)
  have result:=times uf measured
  apply (show (fun x=>f x*(∏t,(2*mu t x)^β t))=(fun x=>ModeChoices.coefficient β (fun j=>v j x) c*∏t,mu t x^(β t)) from ?_) ▸ result
  funext x
  simp only [values,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,count]
  ring

theorem one_owner {H:Type} [Fintype H] [DecidableEq H] {D:H→Type} [∀g,Fintype (D g)]
    (owner:(g:H)→D g→H) (value:(g h:H)→D h→R):
    (∏g,∏h,∏v:D h,if owner h v=g then value g h v else 1)=∏h,∏v:D h,value (owner h v) h v:=by
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl;intro h _
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl;intro v _
  rw [Finset.prod_eq_single (owner h v)]
  · exact if_pos rfl
  · intro g _ ne;exact if_neg ne.symm
  · simp

variable {a B d groups n:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (small:d<a) (t:FinitePrecision.Word (a+1)) (z:R) (β:Address s d n)
def selected (p:Fin B) (g:Fin groups) (x:PBits L p g):R:=
  ModeChoices.coefficient (β p g) (fun i=>if x.1 i then localVal L s t z p g i x.2 else 1-localVal L s t z p g i x.2)
    (fun i v=>if x.1 i then targetCoeff L s small t z p g i v else -targetCoeff L s small t z p g i v)

theorem merged (p:Fin B) (X:(g:Fin groups)→Bits L g):
    (∏g,entry L s small t z β p g (packetBits L g (X g) p))=
      ∏g,selected L s small t z β p g (packetBits L g (X g) p)*
        ∏v:Target s p g d n,(measurement L p (src s p v.1.val) v.1.val v.2.val
          (packetBits L _ (X _) p).2)^(β p g v):=by
  simp_rw [←computed_entry L s small t z β]
  unfold computed selected sourcePowers
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  apply congrArg₂ (·*·) rfl
  exact one_owner (fun h (v:Target s p h d n)=>src s p v.1.val)
    (fun g h (v:Target s p h d n)=>measurement L p g v.1.val v.2.val (packetBits L g (X g) p).2^β p h v)

end Paper7.FourCloneMoment.Cube
#print axioms Paper7.FourCloneMoment.Cube.paid
#print axioms Paper7.FourCloneMoment.Cube.merged

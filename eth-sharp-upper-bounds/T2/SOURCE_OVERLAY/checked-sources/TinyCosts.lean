import TinyCallback

/-! Resource closure for the same direct signed-sum run: only the
2^q count of physical masks is exponential. All visited intervals
are polynomial in the actual prepared-input bytes, independent of
the number of masks. -/
noncomputable section
namespace SharpETH.Compact.TinyCosts
open Paper7 NativeDfsActive NativeDfsLeaf NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open TinyCallback

theorem source_sizes (x : Job) :
    x.q ≤ x.tiny.source.length ∧ x.p ≤ x.tiny.source.length ∧
      x.d+1 ≤ x.tiny.source.length ∧ x.descriptor.length ≤ x.tiny.source.length := by
  unfold TinySubset.Data.source
  simp only [Product.pair_size,tally,List.length_replicate,Job.tiny]
  omega

theorem req_size (x : Job) :
    requestSize x+1 ≤ 54*(x.tiny.source.length+1) := by
  have sz := source_sizes x
  unfold requestSize
  change 2*x.descriptor.length+2*(7*(1+1)+24*x.q+1)+x.q+2+1 ≤ _
  omega

theorem word_size (x : Job) :
    x.word.length ≤ (x.tiny.source.length+1)^2 := by
  obtain ⟨hq,hp,hd,hs⟩ := source_sizes x
  rw [Job.word,PermissionCoordinateInput.bytes,pow_two]
  exact Nat.mul_le_mul (Nat.le_succ_of_le hd) (Nat.le_succ_of_le hp)

theorem uniform :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A e : ℕ, ∀ x : Job,
      let P := A*(x.tiny.source.length+1)^e
      ∃ t ≤ (2^x.q+1)*P, FileCall.Returns Z o (Fields.word x.tiny.source)
        (Fields.word x.word) t P := by
  obtain ⟨Z,o,A,a,B,b,C,c,run⟩ := executed
  obtain ⟨H,h,grp⟩ := TinySubset.printed_graph.size_bound
  let S := fun n => C*(n+(n+1)^2+1)^c
  let G := fun n => B*(H*(n+1)^h+1)^b
  let T := fun n => A*(54*(n+1))^a
  have polynomial : PolyBound (fun n => S n + G n + (784*3+256)*T n) := by
    dsimp only [S,G,T]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨K,k,pay⟩ := polynomial
  refine ⟨Z,o,K,k,?_⟩
  intro x
  let n := x.tiny.source.length
  let P := K*(n+1)^k
  obtain ⟨t,ht,pass⟩ := run x
  have sa : C*(n+x.word.length+1)^c ≤ S n := Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (by have hw : x.word.length≤(n+1)^2 := word_size x; omega) _)
  have ga : B*(x.tiny.graph.source.length+1)^b ≤ G n := Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right (grp x.tiny) 1) _)
  have ta : A*(requestSize x+1)^a ≤ T n := Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (req_size x) _)
  let r := 2^x.q+1
  have setup : C*(n+x.word.length+1)^c ≤ r*S n :=
    sa.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have extra : 784*3*T n + 256*T n = (784*3+256)*T n := (Nat.add_mul ..).symm
  have max_clock : S n + (G n + 784*3*T n) ≤ P := by
    have p := pay n
    change S n + G n + _ ≤ P at p
    rw [←extra] at p
    omega
  have tbound := Nat.add_le_add setup
    (Nat.mul_le_mul_left r (Nat.add_le_add ga (Nat.mul_le_mul_left (784*3) ta)))
  rw [←Nat.mul_add] at tbound
  refine ⟨t,ht.trans (tbound.trans (Nat.mul_le_mul_left r max_clock)),?_⟩
  apply space_mono pass
  change C*(n+x.word.length+1)^c+B*(x.tiny.graph.source.length+1)^b+
    256*(A*(requestSize x+1)^a) ≤ P
  have p := pay n
  change S n+G n+_ ≤ P at p
  rw [←extra] at p
  have tt := Nat.mul_le_mul_left 256 ta
  omega

#print axioms source_sizes
#print axioms req_size
#print axioms word_size
#print axioms uniform
end SharpETH.Compact.TinyCosts
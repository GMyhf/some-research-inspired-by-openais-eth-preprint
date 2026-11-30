import Paper7.NativeMersenneCEBalance
import Paper7.NativeMersenneMatchingLabels

/-! Exact class loads of the original conditional-expectation printer
on a matching whenever the edge count is divisible by the square of
the word alphabet. The physical packet map is then onto every slot
of every packet on the Mersenne scale. -/
noncomputable section
namespace Paper7.NativeMersenne.GraphFirst
open NativeGraphLabels NativePhysicalSlots.Packing
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem full_tally (p:Fin E→Prop):tallyAt E p=Fintype.card {i//p i}:=by
  classical
  unfold tallyAt
  simp only [Fin.is_lt,true_and,Finset.sum_boole,Fintype.card_subtype,Nat.cast_id]

theorem left_counts (a E n:ℕ) (size:E=W a*n) (c:Words a):tallyAt E (fun i:Fin E=>leftLabel a i=c)=n:=by
  let group_:Fin E→Unit:=fun _=>()
  let box:=boxes group_ (leftLabel a)
  have read (t:ℕ) (u:Words a):box t () u=tallyAt t (fun i:Fin E=>leftLabel a i=u):=congr_tally t (fun _=>⟨And.right,fun h=>⟨rfl,h⟩⟩)
  have greedy (j:Fin E) (u:Words a):box j.val () (leftLabel a j)≤box j.val () u:=by
    have h:=least_loaded false j u
    simpa only [box,boxes,group_,mark,relevant,Bool.false_eq_true,if_false,true_and] using h
  have diff (u v:Words a):box E () u≤box E () v+1:=balanced group_ (leftLabel a) greedy E le_rfl () u v
  have all_:(∑u,box E () u)=Fintype.card (Words a)*n:=by
    have m:=mass E (fun _i:Fin E=>True) (leftLabel a)
    simp only [true_and] at m
    calc (∑u,box E () u)=∑u,tallyAt E (fun i:Fin E=>leftLabel a i=u):=Finset.sum_congr rfl (fun u _=>read _ u)
         _=tallyAt E (fun _i:Fin E=>True):=m
         _=E:=by rw [full_tally];exact Fintype.card_subtype_true.trans (Fintype.card_fin _)
         _=_:=size.trans (congrArg (fun Q=>Q*n) (words_card a).symm)
  exact (read _ _).symm.trans (equal_average _ n diff all_ c)

theorem class_counts (a E n:ℕ) (size:E=W a*(W a*n)) (l r:Words a):
    boxes (E:=E) (leftLabel a) (rightLabel a) E l r=n:=by
  let box:=boxes (E:=E) (leftLabel a) (rightLabel a)
  have greedy (j:Fin E) (u:Words a):box j.val (leftLabel a j) (rightLabel a j)≤box j.val (leftLabel a j) u:=by
    exact least_loaded true j u
  have diff (u v:Words a):box E l u≤box E l v+1:=balanced _ _ greedy E le_rfl l u v
  have sum_:(∑u,box E l u)=Fintype.card (Words a)*n:=
    (mass E (fun i=>leftLabel a i=l) (rightLabel a)).trans ((left_counts _ _ _ size l).trans (congrArg (fun Q=>Q*n) (words_card a).symm))
  exact equal_average _ n diff sum_ r

theorem actual_load (a E n:ℕ) (size:E=W a*(W a*n)) (c:Class a):
    load (graphTag (id:Fin E→Fin E) id a) c=n:=by
  let tag:=graphTag (id:Fin E→Fin E) id a
  have read (i:Fin E):tag i=c ↔ leftLabel a i=c.1 ∧ rightLabel a i=c.2:=Prod.ext_iff
  have e:load tag c=tallyAt E (fun i=>tag i=c):=by
    rw [full_tally];exact (Fintype.card_fin _).symm.trans (@Fintype.card_congr (Fin (load tag c)) {i//tag i=c} _ (@Subtype.fintype _ _ (fun i=>Classical.propDecidable (tag i=c)) _) (fiber tag c).symm)
  exact e.trans ((congr_tally E read).trans (class_counts _ _ _ size ..))

def chosenTag (s:ℕ):Fin (Scale.edges s)→Class (Scale.a s):=graphTag id id _

theorem counts (s:ℕ):∀c,load (chosenTag s) c=Scale.classRepeats s*2^(Scale.a s):=by
  intro c
  apply actual_load
  have q:W (Scale.a s)*W (Scale.a s)=2^(12*Scale.a s):=by
    change (2^6:ℕ)^(Scale.a s)*(2^6)^(Scale.a s)=_;rw [←pow_mul,←pow_add];congr 1;omega
  rw [(Scale.balanced_size s).1,←q];unfold Scale.side;ring

theorem actual_copies (s:ℕ):copies (chosenTag s)=Scale.classRepeats s:=by
  let tag:=chosenTag s
  have majority:peak tag=Scale.classRepeats s*2^(Scale.a s):=by
    apply le_antisymm
    · exact Finset.sup_le (fun i _=>(counts s _).le)
    · have p:0<classes (Scale.a s):=by unfold classes W;positivity
      exact (counts s ((number _).symm ⟨0,p⟩)).ge.trans (Finset.le_sup (f:=fun i=>load tag ((number _).symm i)) (Finset.mem_univ (⟨0,p⟩:Fin (classes (Scale.a s)))))
  unfold copies;rw [majority]
  apply le_antisymm
  · apply (ceilDiv_le_iff_le_mul (Nat.two_pow_pos _)).mpr;rw [Nat.mul_comm]
  · have h:Scale.classRepeats s*2^(Scale.a s)≤(2^(Scale.a s))*((Scale.classRepeats s*2^(Scale.a s)) ⌈/⌉ 2^(Scale.a s)):=
      (ceilDiv_le_iff_le_mul (Nat.two_pow_pos (Scale.a s))).mp (le_refl ((Scale.classRepeats s*2^(Scale.a s)) ⌈/⌉ 2^(Scale.a s)))
    exact Nat.le_of_mul_le_mul_right (h.trans_eq (Nat.mul_comm ..)) (Nat.two_pow_pos _)

theorem packet_total (s:ℕ):packets (chosenTag s)=Scale.allPackets s:=by
  let a:=Scale.a s
  have cap:packets (chosenTag s)*Scale.side s=Scale.edges s:=by
    change classes a*copies (chosenTag s)*2^a=Scale.edges s
    rw [actual_copies,(Scale.balanced_size s).1]
    have q:classes a=2^(12*a):=by change (2^6:ℕ)^a*(2^6)^a=_;rw [←pow_mul,←pow_add];congr 1;omega
    rw [q];change 2^(12*a)*Scale.classRepeats s*2^a=2^a*2^(12*a)*Scale.classRepeats s;ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (Scale.a s)) (cap.trans (Scale.counts s).2.symm)

theorem every_slot (s:ℕ):Function.Bijective (placement (chosenTag s)):=by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨unique _,?_⟩
  simp only [Fintype.card_fin,Fintype.card_prod,packet_total]
  exact (Scale.counts s).2.symm

end Paper7.NativeMersenne.GraphFirst
#print axioms Paper7.NativeMersenne.GraphFirst.actual_load
#print axioms Paper7.NativeMersenne.GraphFirst.every_slot

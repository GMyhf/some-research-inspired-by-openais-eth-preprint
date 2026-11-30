import Paper7.NativeMersenneAsymptotic
import Paper7.NativeMersenneModeAddress

/-! Every pair of six-bit label words has exactly the same number of
full packets. Exactly 63/64 of these cross in coordinate zero. -/
noncomputable section
namespace Paper7.NativeMersenne.Scale
open ModeLabels
open scoped BigOperators

abbrev Tail (s:ℕ):=(Fin (a s-1)→Fin 64)×(Fin (a s-1)→Fin 64)×Fin (classRepeats s)
abbrev PairHead:=Fin 64×Fin 64
abbrev Labelled (s:ℕ):=PairHead×Tail s
def allPackets (s:ℕ):ℕ:=Fintype.card (Labelled s)
def names (s:ℕ):Fin (allPackets s)≃Labelled s:=(Fintype.equivFin _).symm
def symbols (s:ℕ):Symbols (allPackets s) 64:=fun p b=>if b then (names s p).1.2 else (names s p).1.1

theorem equal_classes (s:ℕ) (left right:Fin 64) (u v:Fin (a s-1)→Fin 64):
    Fintype.card {p:Fin (allPackets s) // (names s p).1=(left,right) ∧
      (names s p).2.1=u ∧ (names s p).2.2.1=v}=classRepeats s:=by
  let E:=names s
  let e:{p:Fin (allPackets s) // (E p).1=(left,right) ∧ (E p).2.1=u ∧ (E p).2.2.1=v}≃Fin (classRepeats s):=
    {toFun:=fun p=>(E p.val).2.2.2,
     invFun:=fun j=>⟨E.symm ((left,right),u,v,j),by simp⟩,
     left_inv:=by intro p;apply Subtype.ext;apply E.injective;rw [Equiv.apply_symm_apply]
                  exact Prod.ext p.property.1.symm (Prod.ext p.property.2.1.symm (Prod.ext p.property.2.2.symm rfl)),
     right_inv:=by intro j;simp}
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

def crossingHead:{h:PairHead // h.1≠h.2}≃(x:Fin 64)×{y:Fin 64 // x≠y} where
  toFun h:=⟨h.val.1,h.val.2,h.property⟩
  invFun z:=⟨(z.1,z.2.val),z.2.property⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem head_count:Fintype.card {h:PairHead // h.1≠h.2}=64*63:=by
  rw [Fintype.card_congr crossingHead,Fintype.card_sigma]
  have each (x:Fin 64):Fintype.card {y:Fin 64 // x≠y}=63:=by
    rw [Fintype.card_subtype_compl (fun y=>x=y)]
    have eq_:Fintype.card {y:Fin 64//x=y}=1:=Fintype.card_unique
    rw [eq_,Fintype.card_fin]
  simp only [each,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

def crossed (s:ℕ):Picked (symbols s)≃{h:PairHead // h.1≠h.2}×Tail s where
  toFun p:=(⟨(names s p.val).1,by simpa only [symbols,Bool.false_eq_true,if_false,if_true] using p.property⟩,(names s p.val).2)
  invFun y:=⟨(names s).symm (y.1.val,y.2),by simp [symbols,y.1.property]⟩
  left_inv p:=Subtype.ext (by simp)
  right_inv y:=by simp

theorem tail_size (s:ℕ):Fintype.card (Tail s)=2^(12*(a s-1))*classRepeats s:=by
  simp only [Tail,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  change (2^6:ℕ)^(a s-1)*((2^6:ℕ)^(a s-1)*_) = _
  rw [←pow_mul,←mul_assoc,←pow_add];congr 2;omega

theorem counts (s:ℕ):
    Fintype.card (Picked (symbols s))=chosen s ∧ allPackets s*side s=edges s:=by
  have aa:0<a s:=by unfold a u sq;positivity
  have r:13*a s≤rootLog s:=by change 13*(2*u s)≤131072*u s;omega
  have b:blocks s=64*Fintype.card (Tail s):=by
    rw [blocks,tail_size,classRepeats]
    change 2^_=2^6*(2^_*2^_)
    rw [←pow_add,←pow_add];congr 1;omega
  constructor
  · rw [Fintype.card_congr (crossed s),Fintype.card_prod,head_count,chosen,b];ring
  · change Fintype.card (PairHead×Tail s)*side s=_
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,(balanced_size s).2,b];ring

end Paper7.NativeMersenne.Scale
#print axioms Paper7.NativeMersenne.Scale.counts
#print axioms Paper7.NativeMersenne.Scale.equal_classes

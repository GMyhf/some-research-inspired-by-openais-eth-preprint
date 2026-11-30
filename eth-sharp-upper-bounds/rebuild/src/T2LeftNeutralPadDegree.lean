import T2LeftNeutralPad
import Paper7.NativeDfsOriginalDomain

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NeutralPadding
open Paper7 NativeDfsActive.History NativeDfsNetwork.PortWords

private theorem word_card {E V : Nat} (f : Fin E→Fin V) (v : Fin V)
    (bits : Fin E→Bool) : (word f v bits).length=Fintype.card {i : Fin E // f i=v} := by
  have he := Fintype.card_congr
    (Equiv.ofBijective (edgeAt f v) ⟨(edge_strict f v).injective,edge_onto f v⟩)
  simpa only [word,List.length_map,Fintype.card_fin] using he

theorem actual_old_degree {E V P : Nat} (f : Fin E→Fin V) (v : Fin V) :
    Fintype.card {i : Fin (E+P) // appended f P i=Fin.castAdd P v} =
      Fintype.card {i : Fin E // f i=v} := by
  have hs := congrArg List.length (old_port_order (P:=P) f v (fun _ => false))
  simpa only [word_card] using hs

theorem actual_fresh_degree {E V P : Nat} (f : Fin E→Fin V) (v : Fin P) :
    Fintype.card {i : Fin (E+P) // appended f P i=Fin.natAdd V v}=1 := by
  have hs := congrArg List.length (fresh_port_order f v (fun _ => false))
  simpa only [word_card,List.length_singleton] using hs

theorem actual_appended_peak {E V : Nat} (f : Fin E→Fin V) (P : Nat) (h : 0<P) :
    peak (appended f P)=max (peak f) 1 := by
  apply Nat.le_antisymm
  · unfold peak
    apply Finset.sup_le
    intro v _
    refine Fin.addCases (m:=V) (n:=P) (fun v=>?_) (fun v=>?_) v
    · rw [actual_old_degree]
      exact (lower f v).trans (le_max_left ..)
    · rw [actual_fresh_degree]
      exact le_max_right ..
  · apply max_le
    · apply Finset.sup_le
      intro v _
      rw [←actual_old_degree (P:=P) f v]
      exact lower (appended f P) (Fin.castAdd P v)
    · let v : Fin P := ⟨0,h⟩
      rw [←actual_fresh_degree (P:=P) f v]
      exact lower (appended f P) (Fin.natAdd V v)

theorem actual_padded_maximum (a : Padded) (h : 0<a.padding) :
    maximum a.graph=max (maximum a.a.graph) 1 := by
  change max (peak (appended a.a.graph.x a.padding)) (peak (appended a.a.graph.y a.padding)) =
    max (max (peak a.a.graph.x) (peak a.a.graph.y)) 1
  rw [actual_appended_peak _ _ h,actual_appended_peak _ _ h]
  omega

#print axioms actual_old_degree
#print axioms actual_fresh_degree
#print axioms actual_appended_peak
#print axioms actual_padded_maximum
end SharpETH.Compact.NeutralPadding
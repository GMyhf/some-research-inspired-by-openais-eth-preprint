import Paper7.NativeDfsChildSites

/-! The next active call receives these very endpoint functions.
Each such call has strictly fewer than one eighth as many edges;
the same declared degree envelope holds on both child sides. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.Scan
open NativePhysicalSlots NativePhysicalSlots.Packing NativeGraphLabels
theorem successor_bounds (x:Fin E→Fin V) (y:Fin E→Fin B) (s δ depth:ℕ)
    (pos:0<δ) (large:6≤(s/δ).log2) (active:NativePrinted.leafThreshold s (s/δ).log2<E)
    (dl:∀v,Fintype.card {e:Fin E//x e=v}≤degree s δ)
    (dr:∀w,Fintype.card {e:Fin E//y e=w}≤degree s δ)
    (d:Fin (NativePrinted.exponent (s/δ).log2 depth)) (g:Fin 64):
    let tag:=graphTag x y (NativePrinted.exponent (s/δ).log2 depth)
    let r:=rowGroup x y d;let c:=colGroup x y d
    8*childE x y r c g<E ∧
      (∀v,Fintype.card {e:Fin (childE x y r c g)//leftID x y r c g e=v}≤degree s δ) ∧
      (∀w,Fintype.card {e:Fin (childE x y r c g)//rightID x y r c g (placement tag) e=w}≤degree s δ):=by
  let a:=NativePrinted.exponent (s/δ).log2 depth;let tag:=graphTag x y a
  let r:=rowGroup x y d;let c:=colGroup x y d
  obtain ⟨unique_,_,budget,shrink,_⟩:=packed x y s δ depth pos large active dl dr
  have l:amount (r∘x) g=Fintype.card (lane tag false d g):=amount_card _ _
  have z:amount (c∘y) g=Fintype.card (lane tag true d g):=amount_card _ _
  exact ⟨by change 8*(amount (r∘x) g+amount (c∘y) g)<E;rw [l,z];exact shrink d g,
    old_degree x y r c g (degree s δ) dl dr,fun w=>(packet_degree x y r c g (placement tag) unique_ w).trans budget⟩
end Paper7.NativeDfsNetwork.Scan
#print axioms Paper7.NativeDfsNetwork.Scan.successor_bounds

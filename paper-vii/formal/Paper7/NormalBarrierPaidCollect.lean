import Paper7.NormalBarrierPaidTime

/-! Full finite batches preserve the linear local-time factor without
assuming a polynomial entry workspace. Output word lengths are proved
separately from their literal representations. -/
noncomputable section
namespace Paper7.NormalBarrier.Paid
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open MainUniform MainUniform.SumDispatch NativeDfsBatch
open NativeDfsActive.Storage
variable {α : Type} {src out : α→Files.Word} {gas : α→ℕ}

theorem collect_le (ctx : α → Files.Word) (n : α → ℕ) (f : (x:α) → Fin (n x) → Files.Word)
    (width : α → ℕ) (rows : ∀ x j, (f x j).length ≤ width x)
    (len : Small (fun x => (pair (ctx x) (tally (n x))).length) width)
    (pos : ∀x,0<n x) (fuel : ∀x,0<gas x)
    (items : Paid (key ctx (n:=n)) (fun z => f z.1 z.2) (gas ∘ Sigma.fst)) :
    Paid (fun x => pair (ctx x) (tally (n x))) (fun x => (List.ofFn (f x)).flatten) gas := by
  obtain ⟨D,o,A,e,step⟩ := items
  obtain ⟨M,k,B,b,gather⟩ := NativeDfsBatch.ordinary D o
  obtain ⟨H,l,win⟩ := len
  let per := fun m : ℕ => A*(m+1)^e
  let base := fun m : ℕ => B*(m+m*(H*(m+1)^l)+1)^b
  have poly : PolyBound (fun m => (m+1)*(base m+28*per m)+base m+16*per m) := by
    dsimp only [base,per]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,d,pay⟩ := poly
  refine ⟨M,k,C,d,?_⟩
  intro x
  let p : NativeDfsBatch.Problem := ⟨ctx x,n x⟩
  let m := p.source.length
  let xs := fun j => if h:j<n x then f x ⟨j,h⟩ else []
  have bounds : (ctx x).length+n x ≤ m := by
    simp only [m,p,NativeDfsBatch.Problem.source,Product.pair_size,tally,List.length_replicate];omega
  have visit (j : ℕ) (hj : j<n x) : ∃ t ≤ gas x*per m, FileCall.Returns D o
      (Fields.word (pair (ctx x) (tally j))) (Fields.word (xs j)) t (gas x*per m) := by
    let z : Item n := ⟨x,⟨j,hj⟩⟩
    obtain ⟨t,ht,ret⟩ := step z
    have keylen : (key ctx z).length ≤ m := by
      simp only [key,z,m,p,NativeDfsBatch.Problem.source,Product.pair_size,tally,List.length_replicate];omega
    have lim := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right keylen 1) e)
    rw [show xs j=f x ⟨j,hj⟩ from dif_pos hj]
    have paid:=ht.trans (Nat.mul_le_mul_left (gas x) lim)
    exact ⟨t,paid,space_mono ret paid⟩
  have maxlen (j : ℕ) (hj : j<n x) : (xs j).length ≤ width x := by simpa only [xs,dif_pos hj] using rows x ⟨j,hj⟩
  have total : (collected xs (n x)).length ≤ m*(H*(m+1)^l) :=
    (collected_bound xs (n x) _ maxlen).trans (Nat.mul_le_mul (by omega) (win x))
  obtain ⟨t,ht,ret⟩ := gather p xs (gas x*per m) (gas x*per m) (pos x) visit
  let P := B*(p.source.length+(collected xs (n x)).length+1)^b
  have pcap : P ≤ base m := Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left total m) 1) b)
  have mult := Nat.le_mul_of_pos_left (base m) (fuel x)
  have round_ : P+28*(gas x*per m) ≤ gas x*(base m+28*per m) := by
    rw [Nat.mul_add];nlinarith only [pcap,mult]
  have time := (show t≤(n x+1)*(P+28*(gas x*per m)) from ht).trans
    (Nat.mul_le_mul (show n x+1≤m+1 by omega) round_)
  have final_ := Nat.mul_le_mul_left (gas x) (pay m)
  have regroup : (m+1)*(gas x*(base m+28*per m)) = gas x*((m+1)*(base m+28*per m)) := by ring
  rw [regroup] at time
  have cap : (m+1)*(base m+28*per m)+base m+16*per m ≤ C*(m+1)^d := pay m
  have eq_ : collected xs (n x)=(List.ofFn (f x)).flatten := by
    change (List.range (n x)).flatMap xs=_
    rw [←List.map_coe_finRange,List.flatMap_map,List.ofFn_eq_map,←List.flatMap_def]
    apply List.flatMap_congr;intro j _;simp only [xs,dif_pos j.isLt]
  change FileCall.Returns _ _ _ (Fields.word (collected xs (n x))) _ (P+16*(gas x*per m)) at ret
  rw [eq_] at ret
  exact ⟨t,time.trans (Nat.mul_le_mul_left _ (show (m+1)*(base m+28*per m) ≤ C*(m+1)^d by omega)),time_space ret⟩

end Paper7.NormalBarrier.Paid
#print axioms Paper7.NormalBarrier.Paid.collect_le

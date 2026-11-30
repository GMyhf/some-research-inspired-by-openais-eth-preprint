import Paper7.DensePacketStreamingMachine
import Paper7.MainUniformPricedBatch
import Paper7.NativeValueTotalFile

/-! Ordinary file composition with polynomial space and one selected
exponential time factor. Each indexed callback may take the full
exponential time while the stored answers retain their actual width. -/
noncomputable section
namespace Paper7.DensePacketRing
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open MainUniform MainUniform.SumDispatch NativeDfsBatch
open NativeDfsActive.Storage

def Timed {α : Type} (src out : α → Files.Word) (budget : α → ℕ) : Prop :=
  ∃ M : Decider, ∃ o : Fin M.k, ∃ C d : ℕ, ∀ x,
    ∃ t ≤ budget x * (C*((src x).length+1)^d),
      FileCall.Returns M o (Fields.word (src x)) (Fields.word (out x)) t (C*((src x).length+1)^d)

namespace Timed
variable {α β : Type} {src req ans out : α → Files.Word} {gas : α → ℕ}

theorem reindex (h : Timed src out gas) (f : β → α) : Timed (src ∘ f) (out ∘ f) (gas ∘ f) := by
  obtain ⟨M,o,C,d,p⟩ := h
  exact ⟨M,o,C,d,fun x => p (f x)⟩

theorem pre (before : Prints src req) (h : Timed req out gas) (pos : ∀ x, 0 < gas x) :
    Timed src out gas := by
  obtain ⟨D,o,A,e,run_⟩ := h
  obtain ⟨M,k,B,b,begin_⟩ := forward before D o
  obtain ⟨H,l,lim⟩ := before.size_bound
  let each := fun n : ℕ => A*(H*(n+1)^l+1)^e
  let call := fun n : ℕ => B*(n+1)^b
  have poly : PolyBound (fun n => call n+1+each n) := by
    dsimp only [call,each]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,d,pay⟩ := poly
  refine ⟨M,k,C,d,?_⟩
  intro x
  let n := (src x).length
  have lim_ : A*((req x).length+1)^e ≤ each n :=
    Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right (lim x) _) _)
  obtain ⟨t,ht,res⟩ := run_ x
  obtain ⟨u,hu,done_⟩ := begin_ x _ _ _ res
  have bound : call n+1+each n ≤ C*(n+1)^d := pay n
  have spend := Nat.mul_le_mul_left (gas x) lim_
  have absorb := Nat.le_mul_of_pos_left (call n+1) (pos x)
  have final_ := Nat.mul_le_mul_left (gas x) bound
  rw [Nat.mul_add] at final_
  exact ⟨u,by change u ≤ call n+1+t at hu;change u ≤ gas x*(C*(n+1)^d);omega,
    space_mono done_ (by change max (call n) _ ≤ C*(n+1)^d;omega)⟩

theorem post (h : Timed src ans gas) (finish : Prints (fun x => pair (ans x) (src x)) out)
    (short : Small (fun x => (src x).length) (fun x => (ans x).length)) (pos : ∀x,0<gas x) :
    Timed src out gas := by
  obtain ⟨D,o,A,e,run_⟩ := h
  obtain ⟨M,k,B,b,go⟩ := callback (copy src) finish D o
  obtain ⟨H,l,lim⟩ := short
  let call := fun n : ℕ => B*(n+H*(n+1)^l+1)^b
  let main := fun n : ℕ => A*(n+1)^e
  have poly : PolyBound (fun n => call n+main n) := by
    dsimp only [call,main]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,d,pay⟩ := poly
  refine ⟨M,k,C,d,?_⟩
  intro x
  let n := (src x).length
  have lim_ : B*((src x).length+(ans x).length+1)^b ≤ call n :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left (lim x) _) _) _)
  obtain ⟨t,ht,res⟩ := run_ x
  obtain ⟨u,hu,done_⟩ := go x _ _ res
  have bound : call n+main n ≤ C*(n+1)^d := pay n
  have absorb := Nat.le_mul_of_pos_left (call n) (pos x)
  have final_ := Nat.mul_le_mul_left (gas x) bound
  rw [Nat.mul_add] at final_
  change t≤gas x*main n at ht
  exact ⟨u,by change u ≤ _+t at hu;change u ≤ gas x*(C*(n+1)^d);omega,space_mono done_ (by change _ + main n ≤ C*(n+1)^d;omega)⟩

theorem collect_le (ctx : α → Files.Word) (n : α → ℕ) (f : (x:α) → Fin (n x) → Files.Word)
    (width : α → ℕ) (rows : ∀ x j, (f x j).length ≤ width x)
    (len : Small (fun x => (pair (ctx x) (tally (n x))).length) width)
    (pos : ∀x,0<n x) (fuel : ∀x,0<gas x)
    (items : Timed (key ctx (n:=n)) (fun z => f z.1 z.2) (gas ∘ Sigma.fst)) :
    Timed (fun x => pair (ctx x) (tally (n x))) (fun x => (List.ofFn (f x)).flatten) gas := by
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
      (Fields.word (pair (ctx x) (tally j))) (Fields.word (xs j)) t (per m) := by
    let z : Item n := ⟨x,⟨j,hj⟩⟩
    obtain ⟨t,ht,ret⟩ := step z
    have keylen : (key ctx z).length ≤ m := by
      simp only [key,z,m,p,NativeDfsBatch.Problem.source,Product.pair_size,tally,List.length_replicate];omega
    have lim := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right keylen 1) e)
    rw [show xs j=f x ⟨j,hj⟩ from dif_pos hj]
    exact ⟨t,ht.trans (Nat.mul_le_mul_left (gas x) lim),space_mono ret lim⟩
  have maxlen (j : ℕ) (hj : j<n x) : (xs j).length ≤ width x := by simpa only [xs,dif_pos hj] using rows x ⟨j,hj⟩
  have total : (collected xs (n x)).length ≤ m*(H*(m+1)^l) :=
    (collected_bound xs (n x) _ maxlen).trans (Nat.mul_le_mul (by omega) (win x))
  obtain ⟨t,ht,ret⟩ := gather p xs (gas x*per m) (per m) (pos x) visit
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
  change FileCall.Returns _ _ _ (Fields.word (collected xs (n x))) _ (P+16*per m) at ret
  rw [eq_] at ret
  exact ⟨t,time.trans (Nat.mul_le_mul_left _ (show (m+1)*(base m+28*per m) ≤ C*(m+1)^d by omega)),space_mono ret (by change _≤C*(m+1)^d;omega)⟩

theorem collect (ctx : α → Files.Word) (n : α → ℕ) (f : (x:α) → Fin (n x) → Files.Word)
    (width : α → ℕ) (rows : ∀ x j, (f x j).length = width x)
    (len : Small (fun x => (pair (ctx x) (tally (n x))).length) width)
    (pos : ∀x,0<n x) (fuel : ∀x,0<gas x)
    (items : Timed (key ctx (n:=n)) (fun z => f z.1 z.2) (gas ∘ Sigma.fst)) :
    Timed (fun x => pair (ctx x) (tally (n x))) (fun x => (List.ofFn (f x)).flatten) gas :=
  collect_le ctx n f width (fun x j=>(rows x j).le) len pos fuel items

end Timed
end Paper7.DensePacketRing
#print axioms Paper7.DensePacketRing.Timed.pre
#print axioms Paper7.DensePacketRing.Timed.post
#print axioms Paper7.DensePacketRing.Timed.collect

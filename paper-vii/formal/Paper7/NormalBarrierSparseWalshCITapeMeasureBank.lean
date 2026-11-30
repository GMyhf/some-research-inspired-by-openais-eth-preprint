import Paper7.NormalBarrierQuotientWalshTransform
import Paper7.NormalBarrierSparseWalshCIAcquire
import Mathlib.Data.ZMod.ValMinAbs

/-! One ordinary four-tape run executes every short transform for all
seeds and all masks together. Its input is the interleaved weighted
sample bank and its output is the complete, seed-major bank of signed
bin measurements in lexicographic frequency order. -/
namespace Paper7.NormalBarrier.SparseWalshCI.TapeMeasure
open QuadraticVerifier TraceSlices QuotientRecovery FastWalsh WalshTape
open WordSimulation.MultiTape Storage Condenser FinitePrecision

def flags (w : ℕ) : List (Option (Fin w)) := none::List.ofFn some
def channels (q w : ℕ) := (seeds q).flatMap fun t=>(flags w).map fun f=>(t,f)
theorem channel_length (q w : ℕ) : (channels q w).length=q*(w+1) := by
  have aux (xs:List (Fin q)) : (xs.flatMap (fun t=>(flags w).map fun f=>(t,f))).length=xs.length*(w+1) := by
    induction xs with
    | nil=>simp
    | cons t xs ih=>simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul];simp [flags,Nat.add_comm]
  simpa [channels,seeds] using aux (seeds q)

noncomputable def inputs (C : X w→Bool) (H : Fin q→(X w→ₗ[F]X b)) (tf : Fin q×Option (Fin w)) (x : X b) : ℤ :=
  (2:ℤ)^w*difference (fun j=>(sampleTable C (H tf.1) j).1) tf.2 x

noncomputable def scaled (C : X w→Bool) (H : Fin q→(X w→ₗ[F]X b)) (tf : Fin q×Option (Fin w)) (x : X b) : ℤ :=
  match tf.2 with
  | none=>(2:ℤ)^b*bucket (H tf.1) (walsh C) x
  | some j=>2*((2:ℤ)^b*bucket (H tf.1) (testBit j (walsh C)) x)

theorem coefficient_exact (C : X w→Bool) (H : Fin q→(X w→ₗ[F]X b)) (tf : Fin q×Option (Fin w)) :
    coefficient (inputs C H tf)=scaled C H tf := by
  funext x
  have eq_:=computed C (H tf.1) tf.2 x
  rw [row,processed,(transform_exact _).1] at eq_
  have tab (g : X b→ℤ) : get (tabulate b g).1=g:=funext (reads b g).1
  rw [tab] at eq_
  exact eq_

theorem sample_bound (C : X w→Bool) (H : Fin q→(X w→ₗ[F]X b)) (tf : Fin q×Option (Fin w)) (x : X b) :
    |inputs C H tf x|≤(2:ℤ)^w := by
  rcases tf with ⟨t,h⟩
  cases h with
  | none=>
    simp only [inputs,difference,(sample_exact ..).1,indicator]
    split <;> simp [abs_of_nonneg (show 0≤(2:ℤ)^w by positivity)]
  | some j=>
    simp only [inputs,difference,(sample_exact ..).1,indicator]
    split <;> split <;> simp [abs_of_nonneg (show 0≤(2:ℤ)^w by positivity)]

theorem range_ (C : X w→Bool) (H : Fin q→(X w→ₗ[F]X b)) (tf : Fin q×Option (Fin w)) (x : X b) :
    |scaled C H tf x|≤(2:ℤ)^(b+w) := by
  rw [←coefficient_exact]
  unfold coefficient
  calc
    _ ≤ ∑a:X b, |inputs C H tf a * phase (dot x a)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑_:X b,(2:ℤ)^w := by
      apply Finset.sum_le_sum;intro a _
      have m:=sample_bound C H tf a
      unfold phase;split <;> simpa using m
    _ = _ := by simp [pow_add]

theorem signed_exact (v : ℕ) (z : ℤ) (h : |z|≤(2:ℤ)^v) : (z : Word (v+2)).valMinAbs=z := by
  apply (ZMod.valMinAbs_spec _ _).mpr
  refine ⟨rfl,?_⟩
  have cap : ((2^(v+2):ℕ):ℤ)=(2:ℤ)^v*4:=by push_cast;ring
  have pos : 0<(2:ℤ)^v:=by positivity
  obtain ⟨lb,hb⟩:=abs_le.mp h
  change -((2^(v+2):ℕ):ℤ)<z*2 ∧ z*2≤((2^(v+2):ℕ):ℤ)
  rw [cap];omega

def frame_ (d j : ℕ) (fs : List Digit) :=
  Repeat.frame false (Files.media (Files.dup fs) Files.reusable.entry_) j (Repeat.tickets d)
def device := Repeat.device Files.reusable

noncomputable def raw (C : X w→Bool) (bank : Vector (Blocks w m d) q) :=
  let H:=fun i:Fin q=>matrix (bank[i.val]'i.isLt)
  let b:=m*d
  IntegerFile.pack (b+w+2) (WalshTape.table ((channels q w).map (inputs C H)))
noncomputable def bankFile (C : X w→Bool) (bank : Vector (Blocks w m d) q) :=
  let H:=fun i:Fin q=>matrix (bank[i.val]'i.isLt)
  let b:=m*d
  IntegerFile.pack (b+w+2) ((channels q w).flatMap (fun tf=>(cube b).map (scaled C H tf)))
def budget (q w b : ℕ) := b*(16*((2^b*(q*(w+1)))*(b+w+2))+18)

theorem physical (C : X w→Bool) (bank : Vector (Blocks w m d) q) :
    let b:=m*d
    let src:=frame_ b 0 (raw C bank)
    let dst:=frame_ b b (bankFile C bank)
    ∃t≤budget q w b, WordSimulation.MultiTape.run device src t=dst ∧
      Repeat.fetch device (WordSimulation.MultiTape.run device src t)=none ∧
      ∀ (t : Fin q) (f : Option (Fin w)) (x : X b),
        let z:=scaled C (fun j:Fin q=>matrix (bank[j.val]'j.isLt)) (t,f) x
        (z : Word (b+w+2)).valMinAbs=z := by
  let b:=m*d
  let H:=fun i:Fin q=>matrix (bank[i.val]'i.isLt)
  let fs:=(channels q w).map (inputs C H)
  have len:fs.length=q*(w+1):=by simp only [fs,List.length_map,channel_length]
  have chain_:=Repeat.stages (b+w+1) b (2^b*(q*(w+1))) fs (by rw [len])
  rw [WalshTape.transform] at chain_
  obtain ⟨t,price,path⟩:=Repeat.proceed chain_ 0 b (by omega)
  simp only [zero_add,fs,List.flatMap_map,coefficient_exact] at path
  change WordSimulation.MultiTape.run device (frame_ b 0 (raw C bank)) t=frame_ b b (bankFile C bank) at path
  refine ⟨t,price,path,?_,?_⟩
  · rw [path,device,frame_,Repeat.command];simp [Repeat.dispatch,Repeat.tickets]
  · intro t f x
    exact signed_exact (b+w) _ (range_ C H (t,f) x)

end Paper7.NormalBarrier.SparseWalshCI.TapeMeasure
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeMeasure.physical


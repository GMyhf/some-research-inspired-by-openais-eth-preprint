import Paper7.NormalBarrierSparseWalshCIPrint

/-! The printed frequency list and count are included in the complete
word bill, even when the supplied cap exceeds the whole cube. Each
allocated output key is covered by the already acquired bin grid. -/
namespace Paper7.NormalBarrier.SparseWalshCI.BitWork
open QuadraticVerifier TraceSlices Work Storage Condenser Parameters Trie CircuitEncoding Finset
open scoped BigOperators

theorem lower_build (f : X n→Job α) : 2^n≤(build n f).2+1 := by
  induction n with
  | zero=>simp [build]
  | succ n ih=>
    have l:=ih (fun i=>f (Fin.cons 0 i))
    have r:=ih (fun i=>f (Fin.cons 1 i))
    simp only [build,pow_succ];omega

theorem lower_raw {m d q : ℕ} (C : X v→Job Bool) (bank : Vector (Blocks v m d) q) (t : Fin q) :
    2^(m*d)≤total (acquire C bank) := by
  let S:=acquire C bank
  have one:2^(m*d)≤(access S t none).2+1:=by rw [show access S t none=build (m*d) (sampleJob C bank[t.val] none) from stored ..];exact lower_build _
  have row:=single_le_sum (s:=univ) (f:=fun f:Option (Fin v)=>(access S t f).2+1) (fun _ _=>Nat.zero_le _) (mem_univ none)
  have grid:=single_le_sum (s:=univ) (f:=fun j:Fin q=>∑f:Option (Fin v),((access S j f).2+1)) (fun _ _=>Nat.zero_le _) (mem_univ t)
  exact one.trans (row.trans grid)

theorem executable_lower (t s : ℕ) (tp : 0<t) (sp : 0<s) (c : Circuit (Fin w)) :
    min s (2^(prepare w).width)≤(original t s c).2 := by
  let v:=(prepare w).width
  let k:=min s (2^v)
  let lib:=compiler v (3^outer v) (b t 128 v) (m t 128 v k) (d t 128 v)
  let C:=originalJob c
  have grid:=grid_fits t 128 v k tp (lt_min sp (Nat.two_pow_pos _)) (min_le_right ..)
  have samples:=lower_raw C lib.1 ⟨0,Nat.two_pow_pos _⟩
  have price:=grid.trans samples
  change k≤lib.2+total (acquire C lib.1)+_+_+1
  omega

theorem clamped (t s : ℕ) (c : Circuit (Fin w)) : original t (min s (2^(prepare w).width)) c=original t s c := by
  have same {v : ℕ} (C : X v→Job Bool) : execute_ t (min s (2^v)) C=execute_ t s C:=by
    let action (k : ℕ):=let lib:=compiler v (3^outer v) (b t 128 v) (m t 128 v k) (d t 128 v)
                        let raw:=acquire C lib.1
                        let done_:=close raw
                        let A:=storedBank done_
                        let h:=fun j i=>hashJob (lib.1[j.val]'j.isLt) i
                        let z:=iterate_ h A k (readCap (m t 128 v k*d t 128 v)) ⟨0,Nat.two_pow_pos _⟩ (v+v+1)
                        (z.1,lib.2+total raw+total done_+z.2+1)
    change action (min (min s (2^v)) (2^v))=action (min s (2^v))
    exact congrArg action (by omega)
  exact same _

theorem printed_clamped (t s : ℕ) (c : Circuit (Fin w)) : report t (min s (2^(prepare w).width)) c=report t s c := by
  simp only [report,clamped]

theorem printed_rate (t s : ℕ) (tp : 0<t) (sp : 0<s) (c : Circuit (Fin w)) :
    let p:=shape t (prepare w).width c.gates
    (report t s c).2≤(circuitExecution t s c).2*(100*(p+1)) := by
  let v:=(prepare w).width
  let k:=min s (2^v)
  let M:=(original t s c).2
  let p:=shape t v c.gates
  have pos:0<k:=lt_min sp (Nat.two_pow_pos _)
  have lower:k≤M:=executable_lower t s tp sp c
  have out:=(report_cost t k c)
  change (report t (min s (2^v)) c).2≤(original t (min s (2^v)) c).2+6*(w+v+5)*(k+1) at out
  rw [printed_clamped,clamped] at out
  have p0:w≤v:=(prepared (predicate c)).2.1
  have p1:v≤p:=by dsimp [p,shape];omega
  have overhead:6*(w+v+5)≤40*(p+1):=by omega
  have prod:=Nat.mul_le_mul overhead (by omega : k+1≤2*M)
  have bound:M+6*(w+v+5)*(k+1)≤M*(100*(p+1)):=by nlinarith only [prod,Nat.zero_le M,Nat.zero_le (p*M)]
  exact out.trans ((original_eq t s c) ▸ bound)

end Paper7.NormalBarrier.SparseWalshCI.BitWork
#print axioms Paper7.NormalBarrier.SparseWalshCI.BitWork.printed_rate

import Paper7.QuantumSamplerRouteClock

/-! Stop at the actual frozen result or immediately after the first
physical coin beyond a requested analysis budget. The machine has no
such cap in its transition table. Every earlier head position is kept
inside the peak-space budget, and each paid marginal is counted once. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open QuantumFairPhysical NativeDfsControl NativeDfsControl.Exchange NativeDfsControl.Exchange.Controller
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages CircuitLanguages.Preparation.Scratch.Map
theorem sufficient_loosen {D:Decider} {o:Fin D.k} {w} {x y:PhysicalState D o} {a b P:ℕ}
    (s:Sufficient D o w x y a P) (h:a≤b):Sufficient D o w x y b P:=by
  obtain ⟨u,hu,c,r⟩:=s;exact ⟨u,hu.trans h,c,r⟩
theorem pre_bound (p:Packet):p.pre.length≤p.original.n:=by
  have h:=used_bound p;unfold Packet.used at h;omega
theorem budgeted [GateTariff] (D:Decider) (o:Fin D.k) (C e:ℕ) (runs:LocalBudget D o C e) (w:ℕ→Bool)
    (src:QuantumKernelRequest.Source) (K:ℕ) (m:ℕ) (p:Packet) (off:ℕ) (c:Fin (FixedOrigin.binary D o).q→Bool)
    (original:p.original=src) (upto:off≤K) (seen:p.depth≤off) (rem_:p.pre.length+off+m=src.n+K):
    let B:=basic C e (rawSize src+K);let H:=core C e src
    Arrived D o w K (homeState D o c p off) (allowance src.n K B H p.pre.length off p.used) B:=by
  let B:=basic C e (rawSize src+K);let H:=core C e src
  induction m using Nat.strong_induction_on generalizing p off c with
  | h m ih=>
    have prim:=pre_bound p;rw [original] at prim
    have book:=used_bound p;rw [original] at book
    have one:=one_fuel src.n K B H p.pre.length off p.used (credited p) book
    have follow (q:Packet) (j:ℕ) (d:Fin (FixedOrigin.binary D o).q→Bool)
        (valid:q.original=src) (inside:j≤K) (local_:q.depth≤j) (step:q.pre.length+j=p.pre.length+off+1)
        (paid:q.used=p.used+credited p) (arrived:Sufficient D o w (homeState D o c p off) (homeState D o d q j) (B+credited p*H) B):
        Arrived D o w K (homeState D o c p off) (allowance src.n K B H p.pre.length off p.used) B:=by
      have lim:=pre_bound q;rw [valid] at lim
      have paidlim:=used_bound q;rw [valid] at paidlim
      have lt:m-1<m:=by omega
      obtain ⟨z,end_,rest⟩:=ih (m-1) lt q j d valid inside local_ (by omega)
      have eq_:=fuel_next src.n K B H p.pre.length off p.used (credited p) q.pre.length j q.used
        prim lim upto inside step paid (by omega)
      exact ⟨z,end_,eq_ ▸ within_join arrived rest⟩
    cases route p with
    | advance f out from_ more paid=>
      obtain ⟨d,arrive⟩:=advance_clock D o C e runs p f K off (seen.trans upto) out w c
      rw [original] at arrive
      apply follow (.fresh_ f) off d (from_.trans original) upto (Nat.zero_le _) _ paid arrive
      change f.pre.length+off=p.pre.length+off+1;omega
    | request z out from_ same depth paid=>
      let q:=Packet.coin (w off,z)
      have arrived:=coin_clock D o C e runs p z K off (seen.trans upto) out w c
      rw [original] at arrived
      by_cases room:off<K
      · apply follow q (off+1) (fun _=>false) (from_.trans original) (by omega) (by change z.bits.length≤off+1;omega)
          _ (paid _) arrived
        change z.pre.length+(off+1)=p.pre.length+off+1;rw [same];omega
      · refine ⟨homeState D o (fun _=>false) q (off+1),Or.inr ?_,sufficient_loosen arrived one⟩
        change K<off+1;omega
    | stop y out _=>
      have arrived:=stop_clock D o C e runs p y K off (seen.trans upto) out w c
      rw [original] at arrived
      exact ⟨terminal D o y off,Or.inl ⟨y,off,rfl⟩,sufficient_loosen arrived one⟩
#print axioms budgeted
end Paper7.QuantumSamplingBranch
end

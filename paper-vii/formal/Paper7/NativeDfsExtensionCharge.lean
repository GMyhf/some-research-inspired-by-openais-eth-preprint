import Paper7.NativeDfsExtensionVertex
import Paper7.NativeDfsVertexCharge
/-! Both tags return the full power-basis row. Its byte length and the physical
metadata scan are bounded by the actual leaf job, including its chosen modulus. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsLeaf.OwnerFile Local
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

private theorem raw_reply (j : NativeDfsLeaf.LocalCall.CreatedEntry) (tag : Bool) :
    let n:=(j.metadata.file tag).length+1
    j.answer.length≤n^3 ∧ j.metadata.request.length≤n := by
  let n:=(j.metadata.file tag).length+1
  obtain ⟨p,l,e,req⟩:=History.metadata_bounds j.metadata tag
  have h:(j.ell*(j.n+1))*j.p≤(n*n)*n:=Nat.mul_le_mul (Nat.mul_le_mul (l.trans (Nat.le_succ _)) (e.trans (Nat.le_succ _))) (p.trans (Nat.le_succ _))
  exact ⟨(PermissionCoordinateInput.bytes ..).le.trans (by rw [pow_succ,pow_two];exact h),req.trans (Nat.le_succ _)⟩

private theorem reply_bounds (j : Local.Job) :
    let n:=(source j).length+1
    (returned j).length≤n^3 ∧ (metadata j).request.length≤n := by
  cases j with
  | inl x=>exact raw_reply x false
  | inr x=>exact raw_reply x true

theorem archive_source:∃A e:ℕ,∀v:Access,v.bytes+1≤A*(v.frame.job.source.length+1)^e:=by
  obtain ⟨B,k,ask⟩:=NativeDfsLeaf.OwnerFile.request.size_bound
  obtain ⟨H,j,find_⟩:=Local.lookup.size_bound
  let host:=fun n=>B*(7*(n+1))^k
  let job:=fun n=>H*(host n+1)^j
  have ph:PolyBound host:=by
    unfold host;repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  have pj:PolyBound job:=by
    unfold job;repeat' first|exact ph|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  have fee:PolyBound (fun n=>host n+job n+(job n+1)^3+(job n+1)+1):=by
    repeat' first|exact ph|exact pj|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul
  obtain ⟨C,e,pays⟩:=fee
  refine ⟨C,e,?_⟩;intro v
  let n:=v.frame.job.source.length
  have ext:=Leaf.Bare.source_extent v.frame.job
  change v.frame.graph.file.length+(Leaf.head v.frame.working).length+(v.frame.graph.V+v.frame.graph.H)+v.frame.graph.E≤n at ext
  have i:v.site.vertex.val<v.frame.graph.V+v.frame.graph.H:=v.site.vertex.isLt
  have qs:v.query.source.length+1≤7*(n+1):=by
    change (Files.pair (Files.pair v.frame.graph.file (List.ofFn v.site.spin)) (tally v.site.vertex.val)).length+1≤_
    rw [NativeDfsLeaf.Product.pair_size,NativeDfsLeaf.Product.pair_size,List.length_ofFn]
    simp only [tally,List.length_replicate]
    change 2*(2*v.frame.graph.file.length+v.frame.graph.E+1)+v.site.vertex.val+1+1≤7*(n+1)
    omega
  have word:v.query.word.length≤host n:=(ask v.query).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left qs _))
  have found:=find_ v.seen
  rw [v.seen_file] at found
  have bytes_:(source v.seen.site).length≤job n:=found.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right word 1) _))
  have bounds:=reply_bounds v.seen.site
  have out:=(bounds.1).trans (Nat.pow_le_pow_left (Nat.add_le_add_right bytes_ 1) 3)
  have req:=bounds.2.trans (Nat.add_le_add_right bytes_ 1)
  have pay:host n+job n+(job n+1)^3+(job n+1)+1≤C*(n+1)^e:=pays n
  change v.query.word.length+(source v.seen.site).length+(returned v.seen.site).length+(metadata v.seen.site).request.length+1≤C*(n+1)^e
  omega

theorem vertex_uniform (D:Decider) (d:Fin D.k):∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,∀(v:Access) (T W:ℕ),
    v.input.valid D d T W→let P:=C*(v.frame.job.source.length+1)^e
    ∃u≤(v.traffic+1)*P+T,FileCall.Returns Z o (Fields.word v.query.word) (Fields.word v.display) u (P+W):=by
  obtain ⟨Z,o,A,a,run_⟩:=vertex_device D d
  obtain ⟨B,b,chunk⟩:=archive_source
  have fee:PolyBound (fun n=>A*(B*(n+1)^b)^a):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,pays⟩:=fee
  refine ⟨Z,o,C,e,?_⟩;intro v T W valid
  obtain ⟨t,ht,go⟩:=run_ v T W valid
  have limit: A*(v.bytes+1)^a≤C*(v.frame.job.source.length+1)^e:=(Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (chunk v) a)).trans (pays _)
  exact ⟨t,ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ limit) T),space_mono go (Nat.add_le_add_right limit W)⟩
end Paper7.NativeDfsExtension

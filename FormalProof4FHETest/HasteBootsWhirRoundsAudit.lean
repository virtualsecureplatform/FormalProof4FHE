module
import all FormalProof4FHE.HasteBoots.WhirSelectionProfile
import all FormalProof4FHE.HasteBoots.WhirAdaptiveSearch
import all FormalProof4FHE.HasteBoots.WhirAdaptiveInputs
import all FormalProof4FHE.HasteBoots.WhirSearchSurvival
import all FormalProof4FHE.HasteBoots.WhirSearchWork
import all FormalProof4FHE.HasteBoots.WhirLifetimeSearch
import all FormalProof4FHE.HasteBoots.WhirLifetimeGuard
import all FormalProof4FHE.HasteBoots.WhirPowRetries
import all FormalProof4FHE.HasteBoots.WhirGroundQueries
import all FormalProof4FHE.HasteBoots.WhirGroundLaw
import all FormalProof4FHE.HasteBoots.WhirGroundAgreement
import all FormalProof4FHE.HasteBoots.WhirPartialQueries
import all FormalProof4FHE.HasteBoots.WhirQueryBits
import all FormalProof4FHE.HasteBoots.WhirPriorQueries
import all FormalProof4FHE.HasteBoots.WhirSequentialQueries
import all FormalProof4FHE.HasteBoots.WhirRoundSequence
import all FormalProof4FHE.HasteBoots.WhirRoundCompletion
import all FormalProof4FHE.HasteBoots.WhirRoundDistribution
import all FormalProof4FHE.HasteBoots.WhirRoundProduct
import all FormalProof4FHE.HasteBoots.WhirRoundCheck
import all FormalProof4FHE.HasteBoots.WhirRoundFold
import all FormalProof4FHE.HasteBoots.WhirRoundTail
import all FormalProof4FHE.HasteBoots.WhirRoundGuarantee
import all FormalProof4FHE.HasteBoots.WhirRoundExposure
import all FormalProof4FHE.HasteBoots.WhirRoundBinding
import all FormalProof4FHE.HasteBoots.WhirRoundCertificate
import all FormalProof4FHE.HasteBoots.WhirRoundMachine
import all FormalProof4FHE.HasteBoots.WhirRoundProximity
import all FormalProof4FHE.HasteBoots.WhirRoundRecovery
import all FormalProof4FHE.HasteBoots.WhirRoundAllocation
import all FormalProof4FHE.HasteBoots.WhirRoundTerminal
import all FormalProof4FHE.HasteBoots.WhirRoundReceipt
import all FormalProof4FHE.HasteBoots.WhirRoundUnpack
import all FormalProof4FHE.HasteBoots.WhirRoundAlpha
import all FormalProof4FHE.HasteBoots.WhirRoundFinal
import all FormalProof4FHE.HasteBoots.WhirRoundCascade
import all FormalProof4FHE.HasteBoots.WhirRoundSources
import all FormalProof4FHE.HasteBoots.WhirRoundOrigins
import all FormalProof4FHE.HasteBoots.WhirRoundExecuted
import all FormalProof4FHE.HasteBoots.WhirRoundHistory
import all FormalProof4FHE.HasteBoots.WhirRoundSampled
import all FormalProof4FHE.HasteBoots.WhirRoundLinked
import all FormalProof4FHE.HasteBoots.WhirRoundWitness
import all FormalProof4FHE.HasteBoots.WhirRoundChain
import all FormalProof4FHE.HasteBoots.WhirPreludeTrace
import all FormalProof4FHE.HasteBoots.WhirPreludeBranch
import all FormalProof4FHE.HasteBoots.WhirBranchReview
import all FormalProof4FHE.HasteBoots.WhirPreludeReview
import all FormalProof4FHE.HasteBoots.WhirReviewBudget
import all FormalProof4FHE.HasteBoots.WhirStageReserve
import all FormalProof4FHE.HasteBoots.WhirStageLoss
import all FormalProof4FHE.HasteBoots.WhirStageJoint
import all FormalProof4FHE.HasteBoots.WhirAnchorLoss
import all FormalProof4FHE.HasteBoots.WhirProbeJoint
import all FormalProof4FHE.HasteBoots.WhirGuardPrice
import all FormalProof4FHE.HasteBoots.WhirCommandPrice
import all FormalProof4FHE.HasteBoots.WhirScaledPrice
import all FormalProof4FHE.HasteBoots.WhirScaledSelection
import all FormalProof4FHE.HasteBoots.WhirScaledPool
import all FormalProof4FHE.HasteBoots.WhirScaledMiner
import all FormalProof4FHE.HasteBoots.WhirNonceInflation
import all FormalProof4FHE.HasteBoots.WhirNonceReuse
import all FormalProof4FHE.HasteBoots.WhirMinerReuse
import all FormalProof4FHE.HasteBoots.WhirNonceDiscount
import all FormalProof4FHE.HasteBoots.WhirWinnerCost
import all FormalProof4FHE.HasteBoots.WhirDiscountMiner
import all FormalProof4FHE.HasteBoots.WhirVerifierKeys
import all FormalProof4FHE.HasteBoots.WhirNonceEnvelope
import all FormalProof4FHE.HasteBoots.WhirIndexPool
import all FormalProof4FHE.HasteBoots.WhirIndexMiner
import all FormalProof4FHE.HasteBoots.WhirAcceptTransfer
import all FormalProof4FHE.HasteBoots.WhirMinerAudit
import all FormalProof4FHE.HasteBoots.WhirPathFactor
import all FormalProof4FHE.HasteBoots.WhirStatement
import all FormalProof4FHE.HasteBoots.WhirStatementMiner
import all FormalProof4FHE.HasteBoots.WhirRadixRows
import all FormalProof4FHE.HasteBoots.WhirPbsRows
import all FormalProof4FHE.HasteBoots.WhirPbsRotation
import all FormalProof4FHE.HasteBoots.WhirPbsRelation
import all FormalProof4FHE.HasteBoots.WhirPbsEmit
import all FormalProof4FHE.HasteBoots.WhirPbsCompiler
import all FormalProof4FHE.HasteBoots.WhirPbsPlacement
import all FormalProof4FHE.HasteBoots.WhirPbsCase
import all FormalProof4FHE.HasteBoots.WhirPbsWord
import all FormalProof4FHE.HasteBoots.WhirPbsWitness
import all FormalProof4FHE.HasteBoots.WhirPbsHonest
import all FormalProof4FHE.HasteBoots.WhirPbsAssignment
import all FormalProof4FHE.HasteBoots.WhirGateFrame
import all FormalProof4FHE.HasteBoots.WhirPbsFrame
import all FormalProof4FHE.HasteBoots.WhirPbsTransfer
import all FormalProof4FHE.HasteBoots.WhirGateHonest
import all FormalProof4FHE.HasteBoots.WhirGateMessages
import all FormalProof4FHE.HasteBoots.WhirGateBalance
import all FormalProof4FHE.HasteBoots.WhirHonestBatch
import all FormalProof4FHE.HasteBoots.WhirHonestMatrix
import all FormalProof4FHE.HasteBoots.WhirHonestWire
import all FormalProof4FHE.HasteBoots.WhirHonestStatement
import all FormalProof4FHE.HasteBoots.WhirHonestLoop
import all FormalProof4FHE.HasteBoots.WhirHonestGate
import all FormalProof4FHE.HasteBoots.WhirGateFailure
import all FormalProof4FHE.HasteBoots.WhirHonestFork
import all FormalProof4FHE.HasteBoots.WhirHonestPrepare
import all FormalProof4FHE.HasteBoots.WhirHonestPrefix
import all FormalProof4FHE.HasteBoots.WhirHonestCompiled
import all FormalProof4FHE.HasteBoots.WhirHonestSiblings
import all FormalProof4FHE.HasteBoots.WhirHonestTree
import all FormalProof4FHE.HasteBoots.WhirHonestQueries
import all FormalProof4FHE.HasteBoots.WhirHonestBase
import all FormalProof4FHE.HasteBoots.WhirHonestRound
import all FormalProof4FHE.HasteBoots.WhirHonestDraw
import all FormalProof4FHE.HasteBoots.WhirRoundFailure
import all FormalProof4FHE.HasteBoots.WhirHonestFinal
import all FormalProof4FHE.HasteBoots.WhirFinalCode
import all FormalProof4FHE.HasteBoots.WhirHonestExecute
import all FormalProof4FHE.HasteBoots.WhirHonestWeights
import all FormalProof4FHE.HasteBoots.WhirHonestTerminal
import all FormalProof4FHE.HasteBoots.WhirHonestShift
import all FormalProof4FHE.HasteBoots.WhirHonestSource
import all FormalProof4FHE.HasteBoots.WhirHonestInitial
import all FormalProof4FHE.HasteBoots.WhirHonestResponse
import all FormalProof4FHE.HasteBoots.WhirHonestFirst
import all FormalProof4FHE.HasteBoots.WhirHonestStage
import all FormalProof4FHE.HasteBoots.WhirHonestChain
import all FormalProof4FHE.HasteBoots.WhirHonestReplay
import all FormalProof4FHE.HasteBoots.WhirHonestInstall
import all FormalProof4FHE.HasteBoots.WhirHonestFailure
import all FormalProof4FHE.HasteBoots.WhirHonestMasked
import all FormalProof4FHE.HasteBoots.WhirHonestProver
import all FormalProof4FHE.HasteBoots.WhirHonestCompletion
import all FormalProof4FHE.HasteBoots.WhirHonestSlots
import all FormalProof4FHE.HasteBoots.WhirHonestLayout
import all FormalProof4FHE.HasteBoots.WhirHonestGroups
import all FormalProof4FHE.HasteBoots.WhirHonestTemplate
import all FormalProof4FHE.HasteBoots.WhirHonestParent
import all FormalProof4FHE.HasteBoots.WhirHonestDraws
import all FormalProof4FHE.HasteBoots.WhirHonestHeader
import all FormalProof4FHE.HasteBoots.WhirFixedAssignment
import all FormalProof4FHE.HasteBoots.WhirHonestMultiplicity
import all FormalProof4FHE.HasteBoots.WhirHonestRegistered
import all FormalProof4FHE.HasteBoots.WhirHonestRepetitions
import all FormalProof4FHE.HasteBoots.WhirHonestColumns
import all FormalProof4FHE.HasteBoots.WhirHonestCounts
import all FormalProof4FHE.HasteBoots.WhirHonestLookup
import all FormalProof4FHE.HasteBoots.WhirHonestFractions
import all FormalProof4FHE.HasteBoots.WhirHonestEntries
import all FormalProof4FHE.HasteBoots.WhirHonestHistograms
import all FormalProof4FHE.HasteBoots.WhirHonestDeep
import all FormalProof4FHE.HasteBoots.WhirHonestTransforms
import all FormalProof4FHE.HasteBoots.WhirHonestLanes
import all FormalProof4FHE.HasteBoots.WhirHonestPayload
import all FormalProof4FHE.HasteBoots.WhirHonestStageFrames
import all FormalProof4FHE.HasteBoots.WhirHonestPointers
import all FormalProof4FHE.HasteBoots.WhirHonestStageInputs
import all FormalProof4FHE.HasteBoots.WhirHonestBranches
import all FormalProof4FHE.HasteBoots.WhirHonestGateBounds
import all FormalProof4FHE.HasteBoots.WhirHonestLinearRows
import all FormalProof4FHE.HasteBoots.WhirHonestPrefixRows
import all FormalProof4FHE.HasteBoots.WhirHonestSeparation
import all FormalProof4FHE.HasteBoots.WhirHonestGkrRows
import all FormalProof4FHE.HasteBoots.WhirHonestTerminalRows
import all FormalProof4FHE.HasteBoots.WhirHonestBaseRows
import all FormalProof4FHE.HasteBoots.WhirHonestBaseCircuit
import all FormalProof4FHE.HasteBoots.WhirHonestPhysical
import all FormalProof4FHE.HasteBoots.WhirHonestLayerMessages
import all FormalProof4FHE.HasteBoots.WhirHonestLevels
import all FormalProof4FHE.HasteBoots.WhirHonestFractionWords
import all FormalProof4FHE.HasteBoots.WhirHonestStageArithmetic
import all FormalProof4FHE.HasteBoots.WhirHonestArithmetic
import all FormalProof4FHE.HasteBoots.WhirHonestRetries
import all FormalProof4FHE.HasteBoots.WhirHonestPadding
import all FormalProof4FHE.HasteBoots.WhirHonestRetryProver
import all FormalProof4FHE.HasteBoots.WhirHonestStageSampler
import all FormalProof4FHE.HasteBoots.WhirHonestStageFailure
import all FormalProof4FHE.HasteBoots.WhirHonestStageReplay
import all FormalProof4FHE.HasteBoots.WhirHonestStageRun
import all FormalProof4FHE.HasteBoots.WhirHonestGenerated
import all FormalProof4FHE.HasteBoots.WhirHonestRoutes
import all FormalProof4FHE.HasteBoots.WhirHonestStagePair
import all FormalProof4FHE.HasteBoots.WhirHonestPrelude
import all FormalProof4FHE.HasteBoots.WhirHonestCodeword
import all FormalProof4FHE.HasteBoots.WhirHonestSampledDeep
import all FormalProof4FHE.HasteBoots.WhirHonestDeepFields
import all FormalProof4FHE.HasteBoots.WhirHonestResolved
import all FormalProof4FHE.HasteBoots.WhirHonestLogs
import all FormalProof4FHE.HasteBoots.WhirHonestCombined
import all FormalProof4FHE.HasteBoots.WhirHonestCompiledFields
import all FormalProof4FHE.HasteBoots.WhirHonestBank
import all FormalProof4FHE.HasteBoots.WhirHonestChainWriter
import all FormalProof4FHE.HasteBoots.WhirHonestRebind
import all FormalProof4FHE.HasteBoots.WhirHonestBranchWriter
import all FormalProof4FHE.HasteBoots.WhirHonestRegisteredPlan
import all FormalProof4FHE.HasteBoots.WhirHonestPackageWriter
import all FormalProof4FHE.HasteBoots.WhirHonestPackageSampler
import all FormalProof4FHE.HasteBoots.WhirHonestPackageFields
import all FormalProof4FHE.HasteBoots.WhirHonestRootFamily
import all FormalProof4FHE.HasteBoots.WhirHonestPackageRun
import all FormalProof4FHE.HasteBoots.WhirHonestCompiledPackage
import all FormalProof4FHE.HasteBoots.WhirHonestGkrPrefix
import all FormalProof4FHE.HasteBoots.WhirHonestGkrFrames
import all FormalProof4FHE.HasteBoots.WhirHonestGkrLayer
import all FormalProof4FHE.HasteBoots.WhirHonestGkrSweep
import all FormalProof4FHE.HasteBoots.WhirHonestGkrSampler
import all FormalProof4FHE.HasteBoots.WhirHonestLookupSampler
import all FormalProof4FHE.HasteBoots.WhirHonestDeltaSampler
import all FormalProof4FHE.HasteBoots.WhirHonestLookupReplay
import all FormalProof4FHE.HasteBoots.WhirHonestTerminalWriter
import all FormalProof4FHE.HasteBoots.WhirHonestBranchProducer
import all FormalProof4FHE.HasteBoots.WhirHonestLookupReady
import all FormalProof4FHE.HasteBoots.WhirHonestPreludePair
import all FormalProof4FHE.HasteBoots.WhirHonestPackagePrelude
import all FormalProof4FHE.HasteBoots.WhirHonestPathHeader
import all FormalProof4FHE.HasteBoots.WhirHonestCompiledGkr
import all FormalProof4FHE.HasteBoots.WhirHonestCommitPlan
import all FormalProof4FHE.HasteBoots.WhirHonestProducerPair
import all FormalProof4FHE.HasteBoots.WhirHonestCompiledWriter
import all FormalProof4FHE.HasteBoots.WhirHonestWorldReader
import all FormalProof4FHE.HasteBoots.WhirHonestReaderPair
import all FormalProof4FHE.HasteBoots.WhirHonestStageRegistry
import all FormalProof4FHE.HasteBoots.WhirHonestReaderSetup
import all FormalProof4FHE.HasteBoots.WhirHonestRecipeSelection
import all FormalProof4FHE.HasteBoots.WhirHonestRegisteredWriter
import all FormalProof4FHE.HasteBoots.WhirHonestDestinations
import all FormalProof4FHE.HasteBoots.WhirHonestDenseRanks
import all FormalProof4FHE.HasteBoots.WhirHonestDenseBook
import all FormalProof4FHE.HasteBoots.WhirHonestDenseRows
import all FormalProof4FHE.HasteBoots.WhirHonestDenseStage
import all FormalProof4FHE.HasteBoots.WhirHonestCheckedRoutes
import all FormalProof4FHE.HasteBoots.WhirHonestStaticChecks
import all FormalProof4FHE.HasteBoots.WhirHonestStaticWriter
import all FormalProof4FHE.HasteBoots.WhirHonestEncodedReader
import all FormalProof4FHE.HasteBoots.WhirHonestEncodedStage
import all FormalProof4FHE.HasteBoots.WhirHonestEncodedPackage
import all FormalProof4FHE.HasteBoots.WhirHonestEncodedRecipe
import all FormalProof4FHE.HasteBoots.WhirHonestEncodedSetup
import all FormalProof4FHE.HasteBoots.WhirHonestEncodedSymbols
import all FormalProof4FHE.HasteBoots.WhirHonestEncodedWriter
import all FormalProof4FHE.HasteBoots.WhirHonestDenominators
import all FormalProof4FHE.HasteBoots.WhirHonestDenominatorPair
import all FormalProof4FHE.HasteBoots.WhirHonestGuardedProducer
import all FormalProof4FHE.HasteBoots.WhirHonestGuardedChecks
import all FormalProof4FHE.HasteBoots.WhirHonestGuardedWriter
import all FormalProof4FHE.HasteBoots.WhirHonestSparseSource
import all FormalProof4FHE.HasteBoots.WhirHonestSparsePadding
import all FormalProof4FHE.HasteBoots.WhirHonestSparseRecipe
import all FormalProof4FHE.HasteBoots.WhirHonestRetryPosition
import all FormalProof4FHE.HasteBoots.WhirHonestRetryInspect
import all FormalProof4FHE.HasteBoots.WhirHonestRetryRisk
import all FormalProof4FHE.HasteBoots.WhirHonestPaddingCandidates
import all FormalProof4FHE.HasteBoots.WhirHonestPaddingRisk
import all FormalProof4FHE.HasteBoots.WhirHonestGuardRisk
import all FormalProof4FHE.HasteBoots.WhirHonestGuardBudget
import all FormalProof4FHE.HasteBoots.WhirHonestGuardCompletion
import all FormalProof4FHE.HasteBoots.WhirHonestScalarLoss
import all FormalProof4FHE.HasteBoots.WhirHonestScalarSearch
import all FormalProof4FHE.HasteBoots.WhirHonestStageExposure
import all FormalProof4FHE.HasteBoots.WhirHonestStageRisk
import all FormalProof4FHE.HasteBoots.WhirHonestRootProgram
import all FormalProof4FHE.HasteBoots.WhirHonestRootSelector
import all FormalProof4FHE.HasteBoots.WhirHonestSelectedRisk
import all FormalProof4FHE.HasteBoots.WhirHonestRootRisk
import all FormalProof4FHE.HasteBoots.WhirHonestStageHistory
import all FormalProof4FHE.HasteBoots.WhirHonestSampleCompletion
import all FormalProof4FHE.HasteBoots.WhirHonestProgress
import all FormalProof4FHE.HasteBoots.WhirHonestFirstTry
import all FormalProof4FHE.HasteBoots.WhirHonestGkrProgress
import all FormalProof4FHE.HasteBoots.WhirHonestProducerProgress
import all FormalProof4FHE.HasteBoots.WhirHonestFirstGuard
import all FormalProof4FHE.HasteBoots.WhirHonestProducerRisk
import all FormalProof4FHE.HasteBoots.WhirHonestProducerCompletion
import all FormalProof4FHE.HasteBoots.WhirHonestLookupCost
import all FormalProof4FHE.HasteBoots.WhirHonestProducerCost
import all FormalProof4FHE.HasteBoots.WhirHonestRetryExtension
import all FormalProof4FHE.HasteBoots.WhirHonestJointHistory
import all FormalProof4FHE.HasteBoots.WhirHonestFourRoots
import all FormalProof4FHE.HasteBoots.WhirHonestRootSchedule
import all FormalProof4FHE.HasteBoots.WhirHonestFixedSampling
import all FormalProof4FHE.HasteBoots.WhirHonestAddress
import all FormalProof4FHE.HasteBoots.WhirHonestRechain
import all FormalProof4FHE.HasteBoots.WhirHonestChainPosition
import all FormalProof4FHE.HasteBoots.WhirHonestRefresh
import all FormalProof4FHE.HasteBoots.WhirHonestMatch
import all FormalProof4FHE.HasteBoots.WhirHonestMatchedSampling
import all FormalProof4FHE.HasteBoots.WhirHonestRecipeRisk
import all FormalProof4FHE.HasteBoots.WhirHonestRegistryUpdate
import all FormalProof4FHE.HasteBoots.WhirHonestRegistryPlacement
import all FormalProof4FHE.HasteBoots.WhirHonestEarlyRoots
import all FormalProof4FHE.HasteBoots.WhirHonestRegistryReplay
import all FormalProof4FHE.HasteBoots.WhirHonestCombinedRun
import all FormalProof4FHE.HasteBoots.WhirHonestRegistryRun
import all FormalProof4FHE.HasteBoots.WhirHonestRegistryRisk
import all FormalProof4FHE.HasteBoots.WhirInputJoint
import all FormalProof4FHE.HasteBoots.WhirChainReplay
import all FormalProof4FHE.HasteBoots.WhirChainData
import all FormalProof4FHE.HasteBoots.WhirDigestClosure
import all FormalProof4FHE.HasteBoots.WhirJointWitness
import all FormalProof4FHE.HasteBoots.WhirPreludeObserved
import all FormalProof4FHE.HasteBoots.WhirPreludeJoint
import all FormalProof4FHE.HasteBoots.WhirSelectorView
import all FormalProof4FHE.HasteBoots.WhirSelectionBias
import all FormalProof4FHE.HasteBoots.WhirUnrestricted
import all FormalProof4FHE.HasteBoots.WhirSelectionDensity
import all FormalProof4FHE.HasteBoots.WhirCompactSelection
import all FormalProof4FHE.HasteBoots.WhirDisclosure
import all FormalProof4FHE.HasteBoots.WhirAdaptivePool
import all FormalProof4FHE.HasteBoots.WhirLiveSelector
import all FormalProof4FHE.HasteBoots.WhirForcedSelection
import all FormalProof4FHE.HasteBoots.WhirForcedLifetime
import all FormalProof4FHE.HasteBoots.WhirReplayPool
import all FormalProof4FHE.HasteBoots.WhirInputSwitch
import all FormalProof4FHE.HasteBoots.WhirSwitchLogs
import all FormalProof4FHE.HasteBoots.WhirSwitchWork
import all FormalProof4FHE.HasteBoots.WhirInputDegree
import all FormalProof4FHE.HasteBoots.WhirDegreeWitness
import all FormalProof4FHE.HasteBoots.WhirSharpDegree
import all FormalProof4FHE.HasteBoots.WhirInputIncidence
import all FormalProof4FHE.HasteBoots.WhirReadExpectation
import all FormalProof4FHE.HasteBoots.WhirCaseUnion
import all FormalProof4FHE.HasteBoots.WhirCertificateEvent
import all FormalProof4FHE.HasteBoots.WhirCertificateInterval
import all FormalProof4FHE.HasteBoots.WhirCertificateLimit
import all FormalProof4FHE.HasteBoots.WhirOpenPath
import all FormalProof4FHE.HasteBoots.WhirOpenLogs
import all FormalProof4FHE.HasteBoots.WhirPrefixCharge
import all FormalProof4FHE.HasteBoots.WhirOpenLimit
import all FormalProof4FHE.HasteBoots.WhirNonceSelector
import all FormalProof4FHE.HasteBoots.WhirNonceOverlap
import all FormalProof4FHE.HasteBoots.WhirNonceBill
import all FormalProof4FHE.HasteBoots.WhirNonceWindow
import all FormalProof4FHE.HasteBoots.WhirNoncePosterior
import all FormalProof4FHE.HasteBoots.WhirNonceSparse
import all FormalProof4FHE.HasteBoots.WhirNonceRisk
import all FormalProof4FHE.HasteBoots.WhirNonceGrouping
import all FormalProof4FHE.HasteBoots.WhirNonceBudget
import all FormalProof4FHE.HasteBoots.WhirNonceJoin
import all FormalProof4FHE.HasteBoots.WhirNonceSurvival
import all FormalProof4FHE.HasteBoots.WhirAdaptiveNonce
import all FormalProof4FHE.HasteBoots.WhirAdaptiveNonceBudget
import all FormalProof4FHE.HasteBoots.WhirSeededNonce
import all FormalProof4FHE.HasteBoots.WhirMinedCase
import all FormalProof4FHE.HasteBoots.WhirCheckedAudit
import all FormalProof4FHE.HasteBoots.WhirPlanBudget
import all FormalProof4FHE.HasteBoots.WhirInputAudit
import all FormalProof4FHE.HasteBoots.WhirTableInput
import all FormalProof4FHE.HasteBoots.WhirFlatOpening
import all FormalProof4FHE.HasteBoots.WhirSlotScan
import all FormalProof4FHE.HasteBoots.WhirTableAudit
import all FormalProof4FHE.HasteBoots.WhirTableWire
import all FormalProof4FHE.HasteBoots.WhirTableProof
import all FormalProof4FHE.HasteBoots.WhirTableBytes
import all FormalProof4FHE.HasteBoots.WhirSlotFlatten
import all FormalProof4FHE.HasteBoots.WhirTableRows
import all FormalProof4FHE.HasteBoots.WhirTableSlots
import all FormalProof4FHE.HasteBoots.WhirFinishedAudit
import all FormalProof4FHE.HasteBoots.WhirDigestFinish
import all FormalProof4FHE.HasteBoots.WhirLoggedAudit
import all FormalProof4FHE.HasteBoots.WhirLoggedColumns
import all FormalProof4FHE.HasteBoots.WhirWireAudit
import all FormalProof4FHE.HasteBoots.WhirWirePrelude
import all FormalProof4FHE.HasteBoots.WhirMainWire
import all FormalProof4FHE.HasteBoots.WhirProbeAudit
import all FormalProof4FHE.HasteBoots.WhirProbeNumeric
import all FormalProof4FHE.HasteBoots.WhirProbePrice
import all FormalProof4FHE.HasteBoots.WhirProbeBack
import all FormalProof4FHE.HasteBoots.WhirProbeObserved
import all FormalProof4FHE.HasteBoots.WhirProbeChain
import all FormalProof4FHE.HasteBoots.WhirProbeRound
import all FormalProof4FHE.HasteBoots.WhirScheduleRoots
import all FormalProof4FHE.HasteBoots.WhirReaderRoots
import all FormalProof4FHE.HasteBoots.WhirProbeSumcheck
import all FormalProof4FHE.HasteBoots.WhirProbeFold
import all FormalProof4FHE.HasteBoots.WhirProbeUnique
import all FormalProof4FHE.HasteBoots.WhirScalarRoots
import all FormalProof4FHE.HasteBoots.WhirProbeSchedule
import all FormalProof4FHE.HasteBoots.WhirMainProbe
import all FormalProof4FHE.HasteBoots.WhirProbeLength
import all FormalProof4FHE.HasteBoots.WhirProbeCache
import all FormalProof4FHE.HasteBoots.WhirCacheTrial
import all FormalProof4FHE.HasteBoots.WhirShortCache
import all FormalProof4FHE.HasteBoots.WhirAddressAudit
import all FormalProof4FHE.HasteBoots.WhirAddressIdentity
import all FormalProof4FHE.HasteBoots.WhirRowAddress
import all FormalProof4FHE.HasteBoots.WhirAdaptiveAudit
import all FormalProof4FHE.HasteBoots.WhirAdaptiveLink
import all FormalProof4FHE.HasteBoots.WhirAdaptiveStage
import all FormalProof4FHE.HasteBoots.WhirAdaptiveJoint
import all FormalProof4FHE.HasteBoots.WhirAdaptiveGamma
import all FormalProof4FHE.HasteBoots.WhirAdaptiveRows
import all FormalProof4FHE.HasteBoots.WhirAdaptiveMemory
import all FormalProof4FHE.HasteBoots.WhirLinkedAudit
import all FormalProof4FHE.HasteBoots.WhirMuGate
import all FormalProof4FHE.HasteBoots.WhirMuAnchor
import all FormalProof4FHE.HasteBoots.WhirUniqueScalar
import all FormalProof4FHE.HasteBoots.WhirRegisteredAudit
import all FormalProof4FHE.HasteBoots.WhirRootRegistration
import all FormalProof4FHE.HasteBoots.WhirRawAudit
import all FormalProof4FHE.HasteBoots.WhirFalseOpening
import all FormalProof4FHE.HasteBoots.WhirFlexibleCover
import all FormalProof4FHE.HasteBoots.WhirJointCover
import all FormalProof4FHE.HasteBoots.WhirBlockReader
import all FormalProof4FHE.HasteBoots.WhirDemandConflict
import all FormalProof4FHE.HasteBoots.WhirMainDemand
import all FormalProof4FHE.HasteBoots.WhirReaderBudget
import all FormalProof4FHE.HasteBoots.WhirExactReader
import all FormalProof4FHE.HasteBoots.WhirLogReplay
import all FormalProof4FHE.HasteBoots.WhirChosenAudit
import all FormalProof4FHE.HasteBoots.WhirMainRaw
import all FormalProof4FHE.HasteBoots.WhirReaderChoice
import all FormalProof4FHE.HasteBoots.WhirObservedAudit
import all FormalProof4FHE.HasteBoots.WhirMainObserved
import all FormalProof4FHE.HasteBoots.WhirMainHits
import all FormalProof4FHE.HasteBoots.WhirReconstructedAudit
import all FormalProof4FHE.HasteBoots.WhirMainReconstruct
import all FormalProof4FHE.HasteBoots.WhirMainCarry
import all FormalProof4FHE.HasteBoots.WhirMainCache
import all FormalProof4FHE.HasteBoots.WhirMainInitial
import all FormalProof4FHE.HasteBoots.WhirMainConfigured
import all FormalProof4FHE.HasteBoots.WhirMainRouting
import all FormalProof4FHE.HasteBoots.WhirMainLocator
import all FormalProof4FHE.HasteBoots.WhirMainTickets
import all FormalProof4FHE.HasteBoots.WhirMainPath
import all FormalProof4FHE.HasteBoots.WhirMainChecks
import all FormalProof4FHE.HasteBoots.WhirMainSegment
import all FormalProof4FHE.HasteBoots.WhirMainReplay
import all FormalProof4FHE.HasteBoots.WhirMainExchange
import all FormalProof4FHE.HasteBoots.WhirMainColumns
import all FormalProof4FHE.HasteBoots.WhirMainEvidence
import all FormalProof4FHE.HasteBoots.WhirMainOpenings
import all FormalProof4FHE.HasteBoots.WhirVeilAudit
import all FormalProof4FHE.HasteBoots.WhirVeilOffsets
import all FormalProof4FHE.HasteBoots.WhirVeilFirst
import all FormalProof4FHE.HasteBoots.WhirVeilWire
import all FormalProof4FHE.HasteBoots.WhirVeilBatch
import all FormalProof4FHE.HasteBoots.WhirMainStages
import all FormalProof4FHE.HasteBoots.WhirMainInner
import all FormalProof4FHE.HasteBoots.WhirMainFold
import all FormalProof4FHE.HasteBoots.WhirStageAudit
import all FormalProof4FHE.HasteBoots.WhirStageOffsets
import all FormalProof4FHE.HasteBoots.WhirStageReader
import all FormalProof4FHE.HasteBoots.WhirStageAllocation
import all FormalProof4FHE.HasteBoots.WhirStageAcceptance
import all FormalProof4FHE.HasteBoots.WhirStageLedger
import all FormalProof4FHE.HasteBoots.WhirStageExecution
import all FormalProof4FHE.HasteBoots.WhirCausalStages
import all FormalProof4FHE.HasteBoots.WhirCausalVerifier
import all FormalProof4FHE.HasteBoots.WhirCausalExtraction
import all FormalProof4FHE.HasteBoots.WhirCausalSafety
import all FormalProof4FHE.HasteBoots.WhirCausalGamma
import all FormalProof4FHE.HasteBoots.WhirCausalAlpha
import all FormalProof4FHE.HasteBoots.WhirCausalBack
import all FormalProof4FHE.HasteBoots.WhirCausalPull
import all FormalProof4FHE.HasteBoots.WhirCausalQueries
import all FormalProof4FHE.HasteBoots.WhirTrialCoverage
import all FormalProof4FHE.HasteBoots.WhirTrialBuilder
import all FormalProof4FHE.HasteBoots.WhirTrialReplay
import all FormalProof4FHE.HasteBoots.WhirCausalTrial
import all FormalProof4FHE.HasteBoots.WhirCausalMachine
import all FormalProof4FHE.HasteBoots.WhirCausalFold
import all FormalProof4FHE.HasteBoots.WhirCausalTrace
import all FormalProof4FHE.HasteBoots.WhirCausalOod
import all FormalProof4FHE.HasteBoots.WhirKeyCache
import all FormalProof4FHE.HasteBoots.WhirEnvelope
import all FormalProof4FHE.HasteBoots.WhirWireBounds
import all FormalProof4FHE.HasteBoots.WhirWireRecovery
import all FormalProof4FHE.HasteBoots.WhirProofBytes
import all FormalProof4FHE.HasteBoots.WhirOpeningPayload
import all FormalProof4FHE.HasteBoots.WhirRankedQueries
import all FormalProof4FHE.HasteBoots.WhirJointReader
import all FormalProof4FHE.HasteBoots.WhirFiniteReader
import all FormalProof4FHE.HasteBoots.WhirPacketMass
import all FormalProof4FHE.HasteBoots.WhirLossMass
import all FormalProof4FHE.HasteBoots.WhirMachineTransfer
import all FormalProof4FHE.HasteBoots.WhirPrefixCongruence
import all FormalProof4FHE.HasteBoots.WhirLocalMachine
import all FormalProof4FHE.HasteBoots.WhirPreludeReplay
import all FormalProof4FHE.HasteBoots.WhirCheckedMachine
import all FormalProof4FHE.HasteBoots.WhirPreludeCases
import all FormalProof4FHE.HasteBoots.WhirPreludeAudit
import all FormalProof4FHE.HasteBoots.WhirConcreteDomain
import all FormalProof4FHE.HasteBoots.WhirScalarPool
import all FormalProof4FHE.HasteBoots.WhirCompletion
import all FormalProof4FHE.HasteBoots.WhirSeedTiming
import all FormalProof4FHE.HasteBoots.WhirScalarEvidence
import all FormalProof4FHE.HasteBoots.WhirSeedPrefix
import all FormalProof4FHE.HasteBoots.WhirPrefixRisk
import all FormalProof4FHE.HasteBoots.WhirReaderRisk
import all FormalProof4FHE.HasteBoots.WhirFiniteExecution
import all FormalProof4FHE.HasteBoots.WhirRepresentative
import all FormalProof4FHE.HasteBoots.WhirDecodedReader
import all FormalProof4FHE.HasteBoots.WhirOrderedSchedule
import all FormalProof4FHE.HasteBoots.WhirSeedCut
import all FormalProof4FHE.HasteBoots.WhirActiveSchedule
import all FormalProof4FHE.HasteBoots.WhirHistorySchedule
import all FormalProof4FHE.HasteBoots.WhirAutomatic
import all FormalProof4FHE.HasteBoots.WhirTicketReplay
import all FormalProof4FHE.HasteBoots.WhirHistoryView
import all FormalProof4FHE.HasteBoots.WhirAttemptReceipt
import all FormalProof4FHE.HasteBoots.WhirFirstTouch
import all FormalProof4FHE.HasteBoots.WhirAttemptKey
import all FormalProof4FHE.HasteBoots.WhirRootReader
import all FormalProof4FHE.HasteBoots.WhirFirstMachine
import all FormalProof4FHE.HasteBoots.WhirFirstCache
import all FormalProof4FHE.HasteBoots.WhirFirstReader
import all FormalProof4FHE.HasteBoots.WhirDigestReads
import all FormalProof4FHE.HasteBoots.WhirInitialReplay
import all FormalProof4FHE.HasteBoots.WhirCarrySchedule
import all FormalProof4FHE.HasteBoots.WhirCarry
import all FormalProof4FHE.HasteBoots.WhirDynamicSchedule
import all FormalProof4FHE.HasteBoots.WhirDynamicPlan
import all FormalProof4FHE.HasteBoots.WhirDynamicAccess
import all FormalProof4FHE.HasteBoots.WhirNonceLocator
import all FormalProof4FHE.HasteBoots.WhirNonceSchedule
import all FormalProof4FHE.HasteBoots.WhirNonceOffsets
import all FormalProof4FHE.HasteBoots.WhirSchedule
import all FormalProof4FHE.HasteBoots.WhirAnswerMachine
import all FormalProof4FHE.HasteBoots.WhirAnswerCache
import all FormalProof4FHE.HasteBoots.WhirFoldAnswers
import all FormalProof4FHE.HasteBoots.WhirShiftMachine
import all FormalProof4FHE.HasteBoots.WhirShiftBytes
import all FormalProof4FHE.HasteBoots.WhirViewMachine
import all FormalProof4FHE.HasteBoots.WhirTotalView
import all FormalProof4FHE.HasteBoots.WhirBoundaryMachine
import all FormalProof4FHE.HasteBoots.WhirBlockAccess
import all FormalProof4FHE.HasteBoots.WhirAlphaReader
import all FormalProof4FHE.HasteBoots.WhirAlphaPlan
import all FormalProof4FHE.HasteBoots.WhirBindingOrder
import all FormalProof4FHE.HasteBoots.WhirContinuation
import all FormalProof4FHE.HasteBoots.WhirProofLoop
import all FormalProof4FHE.HasteBoots.WhirProofRounds
import all FormalProof4FHE.HasteBoots.WhirProofProgram
import all FormalProof4FHE.HasteBoots.WhirStageWire
import all FormalProof4FHE.HasteBoots.WhirStageTrial
import all FormalProof4FHE.HasteBoots.WhirStageRows
import all FormalProof4FHE.HasteBoots.WhirJointWeights
import all FormalProof4FHE.HasteBoots.WhirJointBatch
import all FormalProof4FHE.HasteBoots.WhirLiftFreeze
import all FormalProof4FHE.HasteBoots.WhirLiftCache
import all FormalProof4FHE.HasteBoots.WhirJointSource
import all FormalProof4FHE.HasteBoots.WhirJointList
import all FormalProof4FHE.HasteBoots.WhirGkrBooks
import all FormalProof4FHE.HasteBoots.WhirGkrTape
import all FormalProof4FHE.HasteBoots.WhirGkrSchedule
import all FormalProof4FHE.HasteBoots.WhirGkrMemory
import all FormalProof4FHE.HasteBoots.WhirGkrTrials
import all FormalProof4FHE.HasteBoots.WhirGkrTree
import all FormalProof4FHE.HasteBoots.WhirGkrRewind
import all FormalProof4FHE.HasteBoots.WhirLiftPhysical
import all FormalProof4FHE.HasteBoots.WhirLiftTerminal
import all FormalProof4FHE.HasteBoots.WhirLiftSource
import all FormalProof4FHE.HasteBoots.WhirTerminalMachine
import all FormalProof4FHE.HasteBoots.WhirTerminalWire
import all FormalProof4FHE.HasteBoots.WhirTerminalCircuit
import all FormalProof4FHE.HasteBoots.WhirGkrTerminal
import all FormalProof4FHE.HasteBoots.WhirUsedSources
import all FormalProof4FHE.HasteBoots.WhirPulled
import all FormalProof4FHE.HasteBoots.WhirGkrLink
import all FormalProof4FHE.HasteBoots.WhirGkrExecution
import all FormalProof4FHE.HasteBoots.WhirGkrCircuit
import all FormalProof4FHE.HasteBoots.WhirGkrLayer
import all FormalProof4FHE.HasteBoots.WhirGkrLayout
import all FormalProof4FHE.HasteBoots.WhirTopCircuit
import all FormalProof4FHE.HasteBoots.WhirTopFraction
import all FormalProof4FHE.HasteBoots.WhirAuxBuilder
import all FormalProof4FHE.HasteBoots.WhirLookupRegistration
import all FormalProof4FHE.HasteBoots.WhirLookupLayout
import all FormalProof4FHE.HasteBoots.WhirLookupTop
import all FormalProof4FHE.HasteBoots.WhirLookupRetry
import all FormalProof4FHE.HasteBoots.WhirDeltaExecution
import all FormalProof4FHE.HasteBoots.WhirLookupWeights
import all FormalProof4FHE.HasteBoots.WhirLookupGroups
import all FormalProof4FHE.HasteBoots.WhirDeltaTransfer
import all FormalProof4FHE.HasteBoots.WhirDeltaParent
import all FormalProof4FHE.HasteBoots.WhirDeltaGroups
import all FormalProof4FHE.HasteBoots.WhirMultiplicity
import all FormalProof4FHE.HasteBoots.WhirForkVerifier
import all FormalProof4FHE.HasteBoots.WhirForkExecution
import all FormalProof4FHE.HasteBoots.WhirForkPath
import all FormalProof4FHE.HasteBoots.WhirForkGates
import all FormalProof4FHE.HasteBoots.WhirForkBridge
import all FormalProof4FHE.HasteBoots.WhirForkCache
import all FormalProof4FHE.HasteBoots.WhirAuxFork
import all FormalProof4FHE.HasteBoots.WhirSeedOrder
import all FormalProof4FHE.HasteBoots.WhirClaimWords
import all FormalProof4FHE.HasteBoots.WhirFinalPath
import all FormalProof4FHE.HasteBoots.WhirPublicRounds
import all FormalProof4FHE.HasteBoots.WhirFinalWeights
import all FormalProof4FHE.HasteBoots.WhirSharedPath
import all FormalProof4FHE.HasteBoots.WhirOpeningRows
import all FormalProof4FHE.HasteBoots.WhirInstanceFrame
import all FormalProof4FHE.HasteBoots.WhirGroupSlots
import all FormalProof4FHE.HasteBoots.WhirAuxMask
import all FormalProof4FHE.HasteBoots.WhirAuxWire
import all FormalProof4FHE.HasteBoots.WhirGatePlan
import all FormalProof4FHE.HasteBoots.WhirGateLoop
import all FormalProof4FHE.HasteBoots.WhirGateWire
import all FormalProof4FHE.HasteBoots.WhirGateReplay
import all FormalProof4FHE.HasteBoots.WhirGateTransfer
import all FormalProof4FHE.HasteBoots.WhirGateSteps
import all FormalProof4FHE.HasteBoots.WhirGateCubic
import all FormalProof4FHE.HasteBoots.WhirGateMask
import all FormalProof4FHE.HasteBoots.WhirLedgerPads
import all FormalProof4FHE.HasteBoots.WhirGateLayout
import all FormalProof4FHE.HasteBoots.WhirLedgerTransfer
import all FormalProof4FHE.HasteBoots.WhirStageReplay
import all FormalProof4FHE.HasteBoots.WhirLedgerCandidates
import all FormalProof4FHE.HasteBoots.WhirStageWeights
import all FormalProof4FHE.HasteBoots.WhirBatchBridge
import all FormalProof4FHE.HasteBoots.WhirCacheAgreement
import all FormalProof4FHE.HasteBoots.WhirBetaCandidates
import all FormalProof4FHE.HasteBoots.WhirEtaBase
import all FormalProof4FHE.HasteBoots.WhirEtaTransfer
import all FormalProof4FHE.HasteBoots.WhirStoppedCache
import all FormalProof4FHE.HasteBoots.WhirEtaCounting
import all FormalProof4FHE.HasteBoots.WhirEtaGeometry
import all FormalProof4FHE.HasteBoots.WhirEtaAgreement
import all FormalProof4FHE.HasteBoots.WhirEtaInterpolation
import all FormalProof4FHE.HasteBoots.WhirAuthenticatedChain
import all FormalProof4FHE.HasteBoots.WhirMerkleCache
import all FormalProof4FHE.HasteBoots.WhirMultiProof
import all FormalProof4FHE.HasteBoots.WhirOodBinding
import all FormalProof4FHE.HasteBoots.WhirFoldTransfer
import all FormalProof4FHE.HasteBoots.WhirCosetEvaluation
import all FormalProof4FHE.HasteBoots.WhirSharedSumcheck
import all FormalProof4FHE.HasteBoots.WhirAuxBatch
import all FormalProof4FHE.HasteBoots.WhirAuxLinear
import all FormalProof4FHE.HasteBoots.WhirPriorScalars
import all FormalProof4FHE.HasteBoots.WhirOtp
import all FormalProof4FHE.HasteBoots.WhirLiftBatch
import all FormalProof4FHE.HasteBoots.WhirGamma
import all FormalProof4FHE.HasteBoots.WhirMaskedTail
import all FormalProof4FHE.HasteBoots.WhirBooleanRows
import all FormalProof4FHE.HasteBoots.WhirRowClaims
import all FormalProof4FHE.HasteBoots.WhirRowReplay
import all FormalProof4FHE.HasteBoots.WhirRowSearch
import all FormalProof4FHE.HasteBoots.WhirDomain
import all FormalProof4FHE.HasteBoots.WhirJointGeometry
import all FormalProof4FHE.HasteBoots.WhirSpace
import all FormalProof4FHE.HasteBoots.WhirOrdinary
import all FormalProof4FHE.HasteBoots.WhirTaylor
import all FormalProof4FHE.HasteBoots.WhirPlane
import all FormalProof4FHE.HasteBoots.WhirFiber
import all FormalProof4FHE.HasteBoots.WhirIncidence
import all FormalProof4FHE.HasteBoots.WhirAgreement
import all FormalProof4FHE.HasteBoots.WhirCandidateLedger
import all FormalProof4FHE.HasteBoots.WhirSharedMachine
import all FormalProof4FHE.HasteBoots.WhirGoldFour
import all FormalProof4FHE.HasteBoots.WhirCounting
import all FormalProof4FHE.HasteBoots.WhirCosetFold
import all FormalProof4FHE.HasteBoots.WhirSharedShake
import all FormalProof4FHE.HasteBoots.WhirNonceSearch
import all FormalProof4FHE.HasteBoots.WhirInterpolation
import all FormalProof4FHE.HasteBoots.WhirLine
import all FormalProof4FHE.HasteBoots.WhirJointQueries
import all FormalProof4FHE.HasteBoots.WhirClassicalRounds

/-- info: 'FormalProof4FHE.HasteBoots.WhirInterpolation.cols_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInterpolation.cols_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirInterpolation.rows_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInterpolation.rows_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirInterpolation.check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInterpolation.check

/-- info: 'FormalProof4FHE.HasteBoots.WhirInterpolation.kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInterpolation.kernel

/-- info: 'FormalProof4FHE.HasteBoots.WhirInterpolation.fixed_interpolant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInterpolation.fixed_interpolant

/-- info: 'FormalProof4FHE.HasteBoots.WhirLine.line_interpolant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLine.line_interpolant

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointQueries.posterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointQueries.posterior

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointQueries.adaptive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointQueries.adaptive

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointQueries.trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointQueries.trial

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointQueries.far_trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointQueries.far_trial

/-- info: 'FormalProof4FHE.HasteBoots.WhirClassicalRounds.aux_last' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirClassicalRounds.aux_last

/-- info: 'FormalProof4FHE.HasteBoots.WhirClassicalRounds.main13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirClassicalRounds.main13

/-- info: 'FormalProof4FHE.HasteBoots.WhirClassicalRounds.main14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirClassicalRounds.main14

/-- info: 'FormalProof4FHE.HasteBoots.WhirClassicalRounds.key13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirClassicalRounds.key13

/-- info: 'FormalProof4FHE.HasteBoots.WhirClassicalRounds.key14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirClassicalRounds.key14

/-- info: 'FormalProof4FHE.HasteBoots.WhirClassicalRounds.aux14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirClassicalRounds.aux14

/-- info: 'FormalProof4FHE.HasteBoots.WhirClassicalRounds.outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirClassicalRounds.outside

/-- info: 'FormalProof4FHE.HasteBoots.WhirClassicalRounds.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirClassicalRounds.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirClassicalRounds.list_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirClassicalRounds.list_cap

/-- info: 'FormalProof4FHE.HasteBoots.WhirClassicalRounds.exceptional_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirClassicalRounds.exceptional_cap

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceSearch.pow_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceSearch.pow_inj

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceSearch.query_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceSearch.query_inj

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceSearch.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceSearch.first

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceSearch.search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceSearch.search

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceSearch.far_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceSearch.far_search

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedShake.shared_trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedShake.shared_trial

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedShake.shared_far_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedShake.shared_far_search

/-- info: 'FormalProof4FHE.HasteBoots.WhirClassicalRounds.dimensions' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirClassicalRounds.dimensions

/-- info: 'FormalProof4FHE.HasteBoots.WhirClassicalRounds.address' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirClassicalRounds.address

/-- info: 'FormalProof4FHE.HasteBoots.WhirClassicalRounds.outside_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirClassicalRounds.outside_search

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetFold.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetFold.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetFold.layer_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetFold.layer_unique

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetFold.bad_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetFold.bad_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetFold.folded_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetFold.folded_search

/-- info: 'FormalProof4FHE.HasteBoots.WhirCounting.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCounting.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirCounting.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCounting.bounds

/-- info: 'FormalProof4FHE.HasteBoots.WhirCounting.bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCounting.bridge

/-- info: 'FormalProof4FHE.HasteBoots.WhirCounting.stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCounting.stage

/-- info: 'FormalProof4FHE.HasteBoots.WhirCounting.tailCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCounting.tailCount

/-- info: 'FormalProof4FHE.HasteBoots.WhirCounting.combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCounting.combine

/-- info: 'FormalProof4FHE.HasteBoots.WhirCounting.close_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCounting.close_list

/-- info: 'FormalProof4FHE.HasteBoots.WhirCounting.intersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCounting.intersection

/-- info: 'FormalProof4FHE.HasteBoots.WhirCounting.johnson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCounting.johnson

/-- info: 'FormalProof4FHE.HasteBoots.WhirCounting.aux_last_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCounting.aux_last_list

/-- info: 'FormalProof4FHE.HasteBoots.WhirCounting.incidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCounting.incidence

/-- info: 'FormalProof4FHE.HasteBoots.WhirCounting.regular_of_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCounting.regular_of_geometry

/-- info: 'FormalProof4FHE.HasteBoots.WhirCounting.gold_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCounting.gold_list

/-- info: 'FormalProof4FHE.HasteBoots.WhirCounting.limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCounting.limits

/-- info: 'FormalProof4FHE.HasteBoots.WhirGoldFour.irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGoldFour.irreducible

/-- info: 'FormalProof4FHE.HasteBoots.WhirGoldFour.basis_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGoldFour.basis_power

/-- info: 'FormalProof4FHE.HasteBoots.WhirGoldFour.card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGoldFour.card

/-- info: 'FormalProof4FHE.HasteBoots.WhirGoldFour.two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGoldFour.two

/-- info: 'FormalProof4FHE.HasteBoots.WhirGoldFour.conditional_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGoldFour.conditional_uniform

/-- info: 'FormalProof4FHE.HasteBoots.WhirGoldFour.eventual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGoldFour.eventual

/-- info: 'FormalProof4FHE.HasteBoots.WhirGoldFour.scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGoldFour.scalar

/-- info: 'FormalProof4FHE.HasteBoots.WhirGoldFour.collapse_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGoldFour.collapse_card

/-- info: 'FormalProof4FHE.HasteBoots.WhirGoldFour.step_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGoldFour.step_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirGoldFour.Message.eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGoldFour.Message.eval

/-- info: 'FormalProof4FHE.HasteBoots.WhirGoldFour.Message.sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGoldFour.Message.sum

/-- info: 'FormalProof4FHE.HasteBoots.WhirGoldFour.Message.degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGoldFour.Message.degree

/-- info: 'FormalProof4FHE.HasteBoots.WhirGoldFour.checked_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGoldFour.checked_step

/-- info: 'FormalProof4FHE.HasteBoots.WhirGoldFour.attempt_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGoldFour.attempt_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirGoldFour.adaptive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGoldFour.adaptive

/-- info: 'FormalProof4FHE.HasteBoots.WhirGoldFour.search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGoldFour.search

/-- info: 'FormalProof4FHE.HasteBoots.WhirGoldFour.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGoldFour.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirGoldFour.sizes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGoldFour.sizes

/-- info: 'FormalProof4FHE.HasteBoots.WhirGoldFour.schedule_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGoldFour.schedule_search

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedMachine.digest' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedMachine.digest

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedMachine.stream' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedMachine.stream

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedMachine.asDigest_bytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedMachine.asDigest_bytes

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedMachine.simulation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedMachine.simulation

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedMachine.unpack' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedMachine.unpack

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedMachine.exposure' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedMachine.exposure

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedMachine.first_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedMachine.first_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedMachine.counts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedMachine.counts

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedMachine.collect_shared' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedMachine.collect_shared

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedMachine.values_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedMachine.values_shared

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedMachine.search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedMachine.search

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedMachine.schedule_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedMachine.schedule_search

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedMachine.first_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedMachine.first_observation

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedMachine.key_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedMachine.key_inj

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedMachine.completed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedMachine.completed

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedMachine.descriptor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedMachine.descriptor

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedMachine.prequeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedMachine.prequeries

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedMachine.fresh_guess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedMachine.fresh_guess

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedMachine.typed_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedMachine.typed_search

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedMachine.typed_schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedMachine.typed_schedule

/-- info: 'FormalProof4FHE.HasteBoots.WhirCandidateLedger.fromCertificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCandidateLedger.fromCertificate

/-- info: 'FormalProof4FHE.HasteBoots.WhirCandidateLedger.auxiliary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCandidateLedger.auxiliary

/-- info: 'FormalProof4FHE.HasteBoots.WhirCandidateLedger.domains' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCandidateLedger.domains

/-- info: 'FormalProof4FHE.HasteBoots.WhirCandidateLedger.Candidates.enumerable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCandidateLedger.Candidates.enumerable

/-- info: 'FormalProof4FHE.HasteBoots.WhirCandidateLedger.Candidates.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCandidateLedger.Candidates.covers

/-- info: 'FormalProof4FHE.HasteBoots.WhirCandidateLedger.pair_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCandidateLedger.pair_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirCandidateLedger.checkpoints' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCandidateLedger.checkpoints

/-- info: 'FormalProof4FHE.HasteBoots.WhirCandidateLedger.extra_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCandidateLedger.extra_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirCandidateLedger.losses_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCandidateLedger.losses_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirCandidateLedger.p13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCandidateLedger.p13

/-- info: 'FormalProof4FHE.HasteBoots.WhirCandidateLedger.p14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCandidateLedger.p14

/-- info: 'FormalProof4FHE.HasteBoots.WhirCandidateLedger.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCandidateLedger.budget

/-- info: 'FormalProof4FHE.HasteBoots.WhirCandidateLedger.work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCandidateLedger.work

/-- info: 'FormalProof4FHE.HasteBoots.WhirCandidateLedger.protocol13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCandidateLedger.protocol13

/-- info: 'FormalProof4FHE.HasteBoots.WhirCandidateLedger.protocol14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCandidateLedger.protocol14

/-- info: 'FormalProof4FHE.HasteBoots.WhirCandidateLedger.mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCandidateLedger.mass

/-- info: 'FormalProof4FHE.HasteBoots.WhirCandidateLedger.local_remaining' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCandidateLedger.local_remaining

/-- info: 'FormalProof4FHE.HasteBoots.WhirCandidateLedger.checked_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCandidateLedger.checked_work

/-- info: 'FormalProof4FHE.HasteBoots.WhirAgreement.kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAgreement.kernel

/-- info: 'FormalProof4FHE.HasteBoots.WhirAgreement.avoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAgreement.avoid

/-- info: 'FormalProof4FHE.HasteBoots.WhirAgreement.interleaved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAgreement.interleaved

/-- info: 'FormalProof4FHE.HasteBoots.WhirAgreement.mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAgreement.mass

/-- info: 'FormalProof4FHE.HasteBoots.WhirAgreement.along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAgreement.along

/-- info: 'FormalProof4FHE.HasteBoots.WhirAgreement.affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAgreement.affine

/-- info: 'FormalProof4FHE.HasteBoots.WhirAgreement.rows_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAgreement.rows_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirAgreement.layer_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAgreement.layer_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirAgreement.tensor_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAgreement.tensor_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirAgreement.line_of_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAgreement.line_of_full

/-- info: 'FormalProof4FHE.HasteBoots.WhirAgreement.affine_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAgreement.affine_full

/-- info: 'FormalProof4FHE.HasteBoots.WhirAgreement.tensor_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAgreement.tensor_full

/-- info: 'FormalProof4FHE.HasteBoots.WhirAgreement.all_spare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAgreement.all_spare

/-- info: 'FormalProof4FHE.HasteBoots.WhirAgreement.scalar_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAgreement.scalar_line

/-- info: 'FormalProof4FHE.HasteBoots.WhirAgreement.adjusted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAgreement.adjusted

/-- info: 'FormalProof4FHE.HasteBoots.WhirAgreement.gold_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAgreement.gold_rows

/-- info: 'FormalProof4FHE.HasteBoots.WhirAgreement.gold_affine_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAgreement.gold_affine_full

/-- info: 'FormalProof4FHE.HasteBoots.WhirAgreement.gold_tensor_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAgreement.gold_tensor_full

/-- info: 'FormalProof4FHE.HasteBoots.WhirAgreement.accidental_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAgreement.accidental_one

/-- info: 'FormalProof4FHE.HasteBoots.WhirAgreement.errors_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAgreement.errors_count

/-- info: 'FormalProof4FHE.HasteBoots.WhirAgreement.exact_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAgreement.exact_graph

/-- info: 'FormalProof4FHE.HasteBoots.WhirAgreement.combine_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAgreement.combine_counts

/-- info: 'FormalProof4FHE.HasteBoots.WhirAgreement.scalar_of_graphs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAgreement.scalar_of_graphs

/-- info: 'FormalProof4FHE.HasteBoots.WhirIncidence.incidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirIncidence.incidence

/-- info: 'FormalProof4FHE.HasteBoots.WhirIncidence.aggregate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirIncidence.aggregate

/-- info: 'FormalProof4FHE.HasteBoots.WhirIncidence.unique_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirIncidence.unique_on

/-- info: 'FormalProof4FHE.HasteBoots.WhirIncidence.graph_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirIncidence.graph_count

/-- info: 'FormalProof4FHE.HasteBoots.WhirIncidence.through_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirIncidence.through_low

/-- info: 'FormalProof4FHE.HasteBoots.WhirIncidence.through_column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirIncidence.through_column

/-- info: 'FormalProof4FHE.HasteBoots.WhirIncidence.reconstruct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirIncidence.reconstruct

/-- info: 'FormalProof4FHE.HasteBoots.WhirIncidence.curve_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirIncidence.curve_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirIncidence.curve_cover_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirIncidence.curve_cover_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirIncidence.graph_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirIncidence.graph_cut

/-- info: 'FormalProof4FHE.HasteBoots.WhirIncidence.surface_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirIncidence.surface_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirIncidence.off_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirIncidence.off_count

/-- info: 'FormalProof4FHE.HasteBoots.WhirIncidence.meet_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirIncidence.meet_once

/-- info: 'FormalProof4FHE.HasteBoots.WhirIncidence.ordinary_graph_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirIncidence.ordinary_graph_count

/-- info: 'FormalProof4FHE.HasteBoots.WhirIncidence.peak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirIncidence.peak

/-- info: 'FormalProof4FHE.HasteBoots.WhirIncidence.ordinary_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirIncidence.ordinary_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirIncidence.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirIncidence.split

/-- info: 'FormalProof4FHE.HasteBoots.WhirIncidence.graphs_of_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirIncidence.graphs_of_sections

/-- info: 'FormalProof4FHE.HasteBoots.WhirIncidence.sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirIncidence.sizes

/-- info: 'FormalProof4FHE.HasteBoots.WhirIncidence.gold_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirIncidence.gold_scalar

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiber.restrict_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiber.restrict_eval

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiber.restrict_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiber.restrict_degree

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiber.singular_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiber.singular_card

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiber.specialize_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiber.specialize_all

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiber.cap_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiber.cap_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiber.fixed_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiber.fixed_count

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiber.regular_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiber.regular_lt

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiber.branch_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiber.branch_count

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiber.finite_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiber.finite_low

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiber.partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiber.partition

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiber.graphs_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiber.graphs_count

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiber.tail_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiber.tail_partition

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiber.counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiber.counted

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiber.sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiber.sizes

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiber.gold_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiber.gold_scalar

/-- info: 'FormalProof4FHE.HasteBoots.WhirIncidence.allocate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirIncidence.allocate

/-- info: 'FormalProof4FHE.HasteBoots.WhirIncidence.graphs_of_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirIncidence.graphs_of_counts

/-- info: 'FormalProof4FHE.HasteBoots.WhirPlane.mem_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPlane.mem_space

/-- info: 'FormalProof4FHE.HasteBoots.WhirPlane.dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPlane.dimension

/-- info: 'FormalProof4FHE.HasteBoots.WhirPlane.width_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPlane.width_mul

/-- info: 'FormalProof4FHE.HasteBoots.WhirPlane.width_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPlane.width_le

/-- info: 'FormalProof4FHE.HasteBoots.WhirPlane.indicator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPlane.indicator

/-- info: 'FormalProof4FHE.HasteBoots.WhirPlane.onto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPlane.onto

/-- info: 'FormalProof4FHE.HasteBoots.WhirPlane.mul_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPlane.mul_mem

/-- info: 'FormalProof4FHE.HasteBoots.WhirPlane.kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPlane.kernel

/-- info: 'FormalProof4FHE.HasteBoots.WhirPlane.positions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPlane.positions

/-- info: 'FormalProof4FHE.HasteBoots.WhirPlane.rank_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPlane.rank_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirPlane.compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPlane.compatible

/-- info: 'FormalProof4FHE.HasteBoots.WhirPlane.difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPlane.difference

/-- info: 'FormalProof4FHE.HasteBoots.WhirPlane.mixed_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPlane.mixed_mono

/-- info: 'FormalProof4FHE.HasteBoots.WhirPlane.intersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPlane.intersection

/-- info: 'FormalProof4FHE.HasteBoots.WhirPlane.proper_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPlane.proper_prime

/-- info: 'FormalProof4FHE.HasteBoots.WhirPlane.prepend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPlane.prepend

/-- info: 'FormalProof4FHE.HasteBoots.WhirPlane.prime_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPlane.prime_pos

/-- info: 'FormalProof4FHE.HasteBoots.WhirPlane.cover_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPlane.cover_aux

/-- info: 'FormalProof4FHE.HasteBoots.WhirPlane.cover_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPlane.cover_chart

/-- info: 'FormalProof4FHE.HasteBoots.WhirPlane.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPlane.evaluate

/-- info: 'FormalProof4FHE.HasteBoots.WhirPlane.equation_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPlane.equation_ne

/-- info: 'FormalProof4FHE.HasteBoots.WhirPlane.equation_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPlane.equation_size

/-- info: 'FormalProof4FHE.HasteBoots.WhirPlane.fixed_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPlane.fixed_chart

/-- info: 'FormalProof4FHE.HasteBoots.WhirPlane.curve_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPlane.curve_cover

/-- info: 'FormalProof4FHE.HasteBoots.WhirPlane.geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPlane.geometry

/-- info: 'FormalProof4FHE.HasteBoots.WhirPlane.gold_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPlane.gold_scalar

/-- info: 'FormalProof4FHE.HasteBoots.WhirTaylor.Expr.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTaylor.Expr.zero

/-- info: 'FormalProof4FHE.HasteBoots.WhirTaylor.Expr.neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTaylor.Expr.neg

/-- info: 'FormalProof4FHE.HasteBoots.WhirTaylor.Expr.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTaylor.Expr.sub

/-- info: 'FormalProof4FHE.HasteBoots.WhirTaylor.Expr.pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTaylor.Expr.pow

/-- info: 'FormalProof4FHE.HasteBoots.WhirTaylor.Expr.sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTaylor.Expr.sum

/-- info: 'FormalProof4FHE.HasteBoots.WhirTaylor.Expr.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTaylor.Expr.realize

/-- info: 'FormalProof4FHE.HasteBoots.WhirTaylor.sep_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTaylor.sep_mul

/-- info: 'FormalProof4FHE.HasteBoots.WhirTaylor.Expr.partial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTaylor.Expr.partial

/-- info: 'FormalProof4FHE.HasteBoots.WhirTaylor.Expr.chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTaylor.Expr.chain

/-- info: 'FormalProof4FHE.HasteBoots.WhirTaylor.scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTaylor.scaled

/-- info: 'FormalProof4FHE.HasteBoots.WhirTaylor.iter_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTaylor.iter_succ

/-- info: 'FormalProof4FHE.HasteBoots.WhirTaylor.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTaylor.step

/-- info: 'FormalProof4FHE.HasteBoots.WhirTaylor.numerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTaylor.numerator

/-- info: 'FormalProof4FHE.HasteBoots.WhirTaylor.padded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTaylor.padded

/-- info: 'FormalProof4FHE.HasteBoots.WhirTaylor.taylor_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTaylor.taylor_sum

/-- info: 'FormalProof4FHE.HasteBoots.WhirTaylor.test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTaylor.test

/-- info: 'FormalProof4FHE.HasteBoots.WhirTaylor.stage_expr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTaylor.stage_expr

/-- info: 'FormalProof4FHE.HasteBoots.WhirTaylor.reconstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTaylor.reconstruction

/-- info: 'FormalProof4FHE.HasteBoots.WhirTaylor.geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTaylor.geometry

/-- info: 'FormalProof4FHE.HasteBoots.WhirTaylor.sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTaylor.sizes

/-- info: 'FormalProof4FHE.HasteBoots.WhirTaylor.factorial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTaylor.factorial

/-- info: 'FormalProof4FHE.HasteBoots.WhirTaylor.gold_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTaylor.gold_geometry

/-- info: 'FormalProof4FHE.HasteBoots.WhirTaylor.gold_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTaylor.gold_list

/-- info: 'FormalProof4FHE.HasteBoots.WhirTaylor.gold_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTaylor.gold_scalar

/-- info: 'FormalProof4FHE.HasteBoots.WhirCandidateLedger.listed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCandidateLedger.listed

/-- info: 'FormalProof4FHE.HasteBoots.WhirCandidateLedger.all_listed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCandidateLedger.all_listed

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrdinary.chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrdinary.chain

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrdinary.scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrdinary.scaled

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrdinary.numerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrdinary.numerator

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrdinary.padded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrdinary.padded

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrdinary.test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrdinary.test

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrdinary.challenge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrdinary.challenge

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrdinary.stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrdinary.stage

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrdinary.restrict_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrdinary.restrict_graph

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrdinary.stage_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrdinary.stage_cover

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrdinary.thin_of_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrdinary.thin_of_off

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrdinary.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrdinary.split

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrdinary.count_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrdinary.count_off

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrdinary.ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrdinary.ordinary

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrdinary.sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrdinary.sizes

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrdinary.gold_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrdinary.gold_full

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrdinary.gold_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrdinary.gold_line

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrdinary.all_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrdinary.all_checked

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrdinary.affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrdinary.affine

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrdinary.folds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrdinary.folds

/-- info: 'FormalProof4FHE.HasteBoots.WhirTaylor.Expr.coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTaylor.Expr.coordinates

/-- info: 'FormalProof4FHE.HasteBoots.WhirAgreement.gold_rows_of_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAgreement.gold_rows_of_line

/-- info: 'FormalProof4FHE.HasteBoots.WhirAgreement.gold_affine_full_of_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAgreement.gold_affine_full_of_line

/-- info: 'FormalProof4FHE.HasteBoots.WhirAgreement.gold_tensor_full_of_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAgreement.gold_tensor_full_of_line

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.dimension

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.mem_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.mem_space

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.deg_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.deg_mul

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.deg_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.deg_mul_le

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.mul_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.mul_mem

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.kernel

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.difference' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.difference

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.rank

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.slope

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.compose

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.strict

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.height_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.height_two

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.free_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.free_coordinate

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.separator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.separator

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.indicator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.indicator

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.peel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.peel

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.encode_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.encode_zero

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.encode_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.encode_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.section_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.section_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.best

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.components

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.along_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.along_comp

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.along_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.along_strict

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.line_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.line_test

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.line_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.line_small

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.mix_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.mix_mono

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.mix_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.mix_add

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.mix_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.mix_pos

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.through' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.through

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.bound_on_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.bound_on_line

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.is_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.is_curve

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.prime_surface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.prime_surface

/-- info: 'FormalProof4FHE.HasteBoots.WhirSpace.surface_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSpace.surface_cover

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointGeometry.Expr.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointGeometry.Expr.zero

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointGeometry.Expr.neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointGeometry.Expr.neg

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointGeometry.Expr.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointGeometry.Expr.sub

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointGeometry.Expr.pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointGeometry.Expr.pow

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointGeometry.Expr.sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointGeometry.Expr.sum

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointGeometry.sep_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointGeometry.sep_mul

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointGeometry.Expr.partial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointGeometry.Expr.partial

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointGeometry.Expr.chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointGeometry.Expr.chain

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointGeometry.scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointGeometry.scaled

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointGeometry.numerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointGeometry.numerator

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointGeometry.padded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointGeometry.padded

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointGeometry.test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointGeometry.test

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointGeometry.Expr.coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointGeometry.Expr.coordinates

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointGeometry.coeff_expr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointGeometry.coeff_expr

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointGeometry.stage_expr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointGeometry.stage_expr

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointGeometry.path_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointGeometry.path_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointGeometry.stage_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointGeometry.stage_cover

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointGeometry.joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointGeometry.joint

/-- info: 'FormalProof4FHE.HasteBoots.WhirDomain.shrink_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDomain.shrink_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirDomain.distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDomain.distinct

/-- info: 'FormalProof4FHE.HasteBoots.WhirDomain.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDomain.checked

/-- info: 'FormalProof4FHE.HasteBoots.WhirDomain.domain_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDomain.domain_injective

/-- info: 'FormalProof4FHE.HasteBoots.WhirDomain.line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDomain.line

/-- info: 'FormalProof4FHE.HasteBoots.WhirDomain.of_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDomain.of_checked

/-- info: 'FormalProof4FHE.HasteBoots.WhirDomain.scheduled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDomain.scheduled

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowSearch.injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowSearch.injective

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowSearch.sampled_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowSearch.sampled_values

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowSearch.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowSearch.charge

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowSearch.search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowSearch.search

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowSearch.locate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowSearch.locate

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowSearch.rows_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowSearch.rows_search

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowSearch.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowSearch.read

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowSearch.chain_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowSearch.chain_run

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowSearch.correlated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowSearch.correlated

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowReplay.key_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowReplay.key_length

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowReplay.extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowReplay.extension

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowReplay.shorter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowReplay.shorter

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowReplay.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowReplay.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowReplay.untouched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowReplay.untouched

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowReplay.collect_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowReplay.collect_done

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowReplay.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowReplay.next

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowReplay.past_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowReplay.past_replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowReplay.past_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowReplay.past_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowReplay.fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowReplay.fresh

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowReplay.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowReplay.charge

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowReplay.reconstruct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowReplay.reconstruct

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowReplay.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowReplay.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowReplay.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowReplay.transfer

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowReplay.correlated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowReplay.correlated

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowReplay.affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowReplay.affine

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrdinary.ordinary_extra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrdinary.ordinary_extra

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrdinary.gold_extra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrdinary.gold_extra

/-- info: 'FormalProof4FHE.HasteBoots.WhirBooleanRows.left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBooleanRows.left

/-- info: 'FormalProof4FHE.HasteBoots.WhirBooleanRows.right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBooleanRows.right

/-- info: 'FormalProof4FHE.HasteBoots.WhirBooleanRows.linear' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBooleanRows.linear

/-- info: 'FormalProof4FHE.HasteBoots.WhirBooleanRows.decode_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBooleanRows.decode_congr

/-- info: 'FormalProof4FHE.HasteBoots.WhirBooleanRows.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBooleanRows.decode_encode

/-- info: 'FormalProof4FHE.HasteBoots.WhirBooleanRows.encode_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBooleanRows.encode_decode

/-- info: 'FormalProof4FHE.HasteBoots.WhirBooleanRows.power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBooleanRows.power

/-- info: 'FormalProof4FHE.HasteBoots.WhirBooleanRows.deep_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBooleanRows.deep_eval

/-- info: 'FormalProof4FHE.HasteBoots.WhirBooleanRows.decode_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBooleanRows.decode_zero

/-- info: 'FormalProof4FHE.HasteBoots.WhirBooleanRows.batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBooleanRows.batch

/-- info: 'FormalProof4FHE.HasteBoots.WhirBooleanRows.equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBooleanRows.equivalent

/-- info: 'FormalProof4FHE.HasteBoots.WhirBooleanRows.false_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBooleanRows.false_row

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowClaims.cancel_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowClaims.cancel_one

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowClaims.of_extra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowClaims.of_extra

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowClaims.line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowClaims.line

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowClaims.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowClaims.transfer

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowClaims.correlated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowClaims.correlated

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowClaims.measures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowClaims.measures

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowReplay.adaptive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowReplay.adaptive

/-- info: 'FormalProof4FHE.HasteBoots.WhirGamma.trials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGamma.trials

/-- info: 'FormalProof4FHE.HasteBoots.WhirGamma.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGamma.count

/-- info: 'FormalProof4FHE.HasteBoots.WhirGamma.draws_of_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGamma.draws_of_chain

/-- info: 'FormalProof4FHE.HasteBoots.WhirGamma.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGamma.complete

/-- info: 'FormalProof4FHE.HasteBoots.WhirGamma.earlier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGamma.earlier

/-- info: 'FormalProof4FHE.HasteBoots.WhirGamma.folded_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGamma.folded_safe

/-- info: 'FormalProof4FHE.HasteBoots.WhirGamma.folded_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGamma.folded_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirGamma.second_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGamma.second_replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirGamma.second_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGamma.second_safe

/-- info: 'FormalProof4FHE.HasteBoots.WhirGamma.completed_observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGamma.completed_observed

/-- info: 'FormalProof4FHE.HasteBoots.WhirGamma.second_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGamma.second_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirGamma.two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGamma.two

/-- info: 'FormalProof4FHE.HasteBoots.WhirMaskedTail.degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMaskedTail.degree

/-- info: 'FormalProof4FHE.HasteBoots.WhirMaskedTail.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMaskedTail.value

/-- info: 'FormalProof4FHE.HasteBoots.WhirMaskedTail.low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMaskedTail.low

/-- info: 'FormalProof4FHE.HasteBoots.WhirMaskedTail.same_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMaskedTail.same_weight

/-- info: 'FormalProof4FHE.HasteBoots.WhirMaskedTail.positions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMaskedTail.positions

/-- info: 'FormalProof4FHE.HasteBoots.WhirMaskedTail.double_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMaskedTail.double_batch

/-- info: 'FormalProof4FHE.HasteBoots.WhirMaskedTail.sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMaskedTail.sigma

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftBatch.unblind_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftBatch.unblind_fold

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftBatch.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftBatch.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftBatch.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftBatch.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftBatch.scheduled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftBatch.scheduled

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftBatch.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftBatch.single

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftBatch.blinded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftBatch.blinded

/-- info: 'FormalProof4FHE.HasteBoots.WhirOtp.eval_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOtp.eval_scaled

/-- info: 'FormalProof4FHE.HasteBoots.WhirOtp.eval_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOtp.eval_block

/-- info: 'FormalProof4FHE.HasteBoots.WhirOtp.eval_joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOtp.eval_joined

/-- info: 'FormalProof4FHE.HasteBoots.WhirOtp.eval_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOtp.eval_wire

/-- info: 'FormalProof4FHE.HasteBoots.WhirOtp.coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOtp.coordinates

/-- info: 'FormalProof4FHE.HasteBoots.WhirOtp.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOtp.recorded

/-- info: 'FormalProof4FHE.HasteBoots.WhirOtp.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOtp.check_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirOtp.authenticated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOtp.authenticated

/-- info: 'FormalProof4FHE.HasteBoots.WhirPriorScalars.replayOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPriorScalars.replayOne

/-- info: 'FormalProof4FHE.HasteBoots.WhirPriorScalars.safeOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPriorScalars.safeOne

/-- info: 'FormalProof4FHE.HasteBoots.WhirPriorScalars.scan_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPriorScalars.scan_replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirPriorScalars.scan_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPriorScalars.scan_safe

/-- info: 'FormalProof4FHE.HasteBoots.WhirPriorScalars.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPriorScalars.stable

/-- info: 'FormalProof4FHE.HasteBoots.WhirPriorScalars.truncate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPriorScalars.truncate

/-- info: 'FormalProof4FHE.HasteBoots.WhirPriorScalars.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPriorScalars.charge

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxLinear.coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxLinear.coeff

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxLinear.degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxLinear.degree

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxLinear.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxLinear.evaluate

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxLinear.head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxLinear.head

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxLinear.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxLinear.count

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxLinear.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxLinear.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxLinear.witness_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxLinear.witness_count

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxLinear.otp_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxLinear.otp_value

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxLinear.Ledger.ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxLinear.Ledger.ledger

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxLinear.Ledger.exact_eqs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxLinear.Ledger.exact_eqs

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxLinear.Terminal.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxLinear.Terminal.terminal

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxLinear.combine_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxLinear.combine_sub

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxLinear.cross_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxLinear.cross_count

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxLinear.fold_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxLinear.fold_count

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxLinear.extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxLinear.extract

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxBatch.add_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxBatch.add_ready

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxBatch.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxBatch.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxBatch.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxBatch.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxBatch.combined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxBatch.combined

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxBatch.opened_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxBatch.opened_checked

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedSumcheck.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedSumcheck.pair

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedSumcheck.horner_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedSumcheck.horner_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedSumcheck.eval_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedSumcheck.eval_fold

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedSumcheck.endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedSumcheck.endpoints

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedSumcheck.difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedSumcheck.difference

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedSumcheck.backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedSumcheck.backward

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedSumcheck.unbatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedSumcheck.unbatch

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedSumcheck.rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedSumcheck.rounds

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedSumcheck.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedSumcheck.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedSumcheck.link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedSumcheck.link

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedSumcheck.shift_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedSumcheck.shift_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedSumcheck.shift_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedSumcheck.shift_back

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedSumcheck.shifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedSumcheck.shifts

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedSumcheck.bridge_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedSumcheck.bridge_back

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedSumcheck.final_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedSumcheck.final_back

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedSumcheck.path_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedSumcheck.path_sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedSumcheck.openings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedSumcheck.openings

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedSumcheck.combined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedSumcheck.combined

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedSumcheck.fold_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedSumcheck.fold_table

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedSumcheck.suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedSumcheck.suffix

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedSumcheck.schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedSumcheck.schedule

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedSumcheck.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedSumcheck.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.reverse_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.reverse_bit

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.split_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.split_value

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.affine

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.butterfly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.butterfly

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.index_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.index_lt

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.opp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.opp

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.reciprocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.reciprocal

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.siblings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.siblings

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.layer_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.layer_code

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.all_layers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.all_layers

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.exact_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.exact_fold

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.power_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.power_sum

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.coeffs_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.coeffs_inj

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.roots

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.count

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.collision

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.injective

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.allowed

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.query

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.traced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.traced

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.trace_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.trace_size

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.shift_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.shift_test

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.bridge

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.terminal

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.pow_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.pow_eval

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.pair_mix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.pair_mix

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.fold_mix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.fold_mix

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.value_mix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.value_mix

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.batch_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.batch_test

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.batch_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.batch_shift

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.scheduled_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.scheduled_max

/-- info: 'FormalProof4FHE.HasteBoots.WhirCosetEvaluation.scheduled_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCosetEvaluation.scheduled_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.address' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.address

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.size

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.cases_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.cases_pair

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.raised' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.raised

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.fiber

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.lift_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.lift_degree

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.lift_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.lift_eval

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.descend_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.descend_poly

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.compressed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.compressed

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.linear

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.cons

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.affine

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.tensor_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.tensor_fold

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.vertex_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.vertex_inj

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.select_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.select_bit

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.select' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.select

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.nz_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.nz_inv

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.reconstruct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.reconstruct

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.poly_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.poly_degree

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.of_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.of_value

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.to_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.to_value

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.unique

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.extract

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.transfer

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.blocks_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.blocks_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.needed

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.recover_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.recover_close

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.search

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.sequential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.sequential

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.adaptive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.adaptive

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.scheduled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.scheduled

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.rate_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.rate_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.scheduled_adaptive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.scheduled_adaptive

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.cap_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.cap_card

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.hit

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.trial

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.first

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.query_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.query_budget

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.combined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.combined

/-- info: 'FormalProof4FHE.HasteBoots.WhirOodBinding.value_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOodBinding.value_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirOodBinding.degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOodBinding.degree

/-- info: 'FormalProof4FHE.HasteBoots.WhirOodBinding.represents_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOodBinding.represents_poly

/-- info: 'FormalProof4FHE.HasteBoots.WhirOodBinding.listed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOodBinding.listed

/-- info: 'FormalProof4FHE.HasteBoots.WhirOodBinding.ties_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOodBinding.ties_count

/-- info: 'FormalProof4FHE.HasteBoots.WhirOodBinding.collision_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOodBinding.collision_count

/-- info: 'FormalProof4FHE.HasteBoots.WhirOodBinding.clash_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOodBinding.clash_count

/-- info: 'FormalProof4FHE.HasteBoots.WhirOodBinding.select_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOodBinding.select_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirOodBinding.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOodBinding.unique

/-- info: 'FormalProof4FHE.HasteBoots.WhirOodBinding.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOodBinding.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirOodBinding.value_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOodBinding.value_congr

/-- info: 'FormalProof4FHE.HasteBoots.WhirOodBinding.shift_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOodBinding.shift_eval

/-- info: 'FormalProof4FHE.HasteBoots.WhirOodBinding.coverage_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOodBinding.coverage_target

/-- info: 'FormalProof4FHE.HasteBoots.WhirOodBinding.from_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOodBinding.from_shift

/-- info: 'FormalProof4FHE.HasteBoots.WhirOodBinding.pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOodBinding.pull

/-- info: 'FormalProof4FHE.HasteBoots.WhirOodBinding.back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOodBinding.back

/-- info: 'FormalProof4FHE.HasteBoots.WhirOodBinding.folds_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOodBinding.folds_congr

/-- info: 'FormalProof4FHE.HasteBoots.WhirOodBinding.canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOodBinding.canonical

/-- info: 'FormalProof4FHE.HasteBoots.WhirOodBinding.slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOodBinding.slots

/-- info: 'FormalProof4FHE.HasteBoots.WhirOodBinding.block_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOodBinding.block_sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirOodBinding.shift_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOodBinding.shift_sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirOodBinding.transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOodBinding.transition

/-- info: 'FormalProof4FHE.HasteBoots.WhirOodBinding.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOodBinding.terminal

/-- info: 'FormalProof4FHE.HasteBoots.WhirOodBinding.connect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOodBinding.connect

/-- info: 'FormalProof4FHE.HasteBoots.WhirOodBinding.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOodBinding.finish

/-- info: 'FormalProof4FHE.HasteBoots.WhirOodBinding.chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOodBinding.chain

/-- info: 'FormalProof4FHE.HasteBoots.WhirOodBinding.chain_numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOodBinding.chain_numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.fixed

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.node_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.node_length

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.node_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.node_inj

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.single_child' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.single_child

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.grouped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.grouped

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.parent_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.parent_mem

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.target_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.target_mem

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.target_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.target_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.resolve_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.resolve_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.descend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.descend

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.hashed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.hashed

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.binding

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.failure

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.raw_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.raw_inj

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.array_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.array_len

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.array_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.array_inj

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.raw_len' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.raw_len

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.quartic_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.quartic_inj

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.quartic_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.quartic_len

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.ext_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.ext_inj

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.plain_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.plain_inj

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.ext_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.ext_binding

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.grouped_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.grouped_binding

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.mixed_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.mixed_fold

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.linked

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.base_linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.base_linked

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.ext_linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.ext_linked

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.ext_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.ext_final

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.parent_source' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.parent_source

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.root_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.root_query

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.bound_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.bound_length

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.bound_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.bound_inj

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.metadata_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.metadata_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.bound_descriptor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.bound_descriptor

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiProof.examples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiProof.examples

/-- info: 'FormalProof4FHE.HasteBoots.WhirMerkleCache.mem_keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMerkleCache.mem_keys

/-- info: 'FormalProof4FHE.HasteBoots.WhirMerkleCache.truthful_view' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMerkleCache.truthful_view

/-- info: 'FormalProof4FHE.HasteBoots.WhirMerkleCache.history_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMerkleCache.history_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirMerkleCache.reveal_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMerkleCache.reveal_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirMerkleCache.replay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMerkleCache.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirMerkleCache.prefix_seen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMerkleCache.prefix_seen

/-- info: 'FormalProof4FHE.HasteBoots.WhirMerkleCache.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMerkleCache.stable

/-- info: 'FormalProof4FHE.HasteBoots.WhirMerkleCache.fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMerkleCache.fresh

/-- info: 'FormalProof4FHE.HasteBoots.WhirMerkleCache.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMerkleCache.charge

/-- info: 'FormalProof4FHE.HasteBoots.WhirMerkleCache.prior_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMerkleCache.prior_card

/-- info: 'FormalProof4FHE.HasteBoots.WhirMerkleCache.cache_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMerkleCache.cache_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirMerkleCache.prior_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMerkleCache.prior_mem

/-- info: 'FormalProof4FHE.HasteBoots.WhirMerkleCache.onset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMerkleCache.onset

/-- info: 'FormalProof4FHE.HasteBoots.WhirMerkleCache.collision_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMerkleCache.collision_hit

/-- info: 'FormalProof4FHE.HasteBoots.WhirMerkleCache.adds_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMerkleCache.adds_hit

/-- info: 'FormalProof4FHE.HasteBoots.WhirMerkleCache.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMerkleCache.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirMerkleCache.safety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMerkleCache.safety

/-- info: 'FormalProof4FHE.HasteBoots.WhirMerkleCache.exists_cut' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMerkleCache.exists_cut

/-- info: 'FormalProof4FHE.HasteBoots.WhirMerkleCache.cut_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMerkleCache.cut_le

/-- info: 'FormalProof4FHE.HasteBoots.WhirMerkleCache.cut_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMerkleCache.cut_stable

/-- info: 'FormalProof4FHE.HasteBoots.WhirMerkleCache.adaptive_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMerkleCache.adaptive_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirMerkleCache.adaptive_safety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMerkleCache.adaptive_safety

/-- info: 'FormalProof4FHE.HasteBoots.WhirMerkleCache.protected_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMerkleCache.protected_card

/-- info: 'FormalProof4FHE.HasteBoots.WhirMerkleCache.openings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMerkleCache.openings

/-- info: 'FormalProof4FHE.HasteBoots.WhirMerkleCache.adaptive_openings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMerkleCache.adaptive_openings

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuthenticatedChain.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuthenticatedChain.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuthenticatedChain.group_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuthenticatedChain.group_accept

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuthenticatedChain.ext_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuthenticatedChain.ext_accept

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuthenticatedChain.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuthenticatedChain.one

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuthenticatedChain.many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuthenticatedChain.many

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuthenticatedChain.combined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuthenticatedChain.combined

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuthenticatedChain.eight_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuthenticatedChain.eight_cost

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuthenticatedChain.auxiliary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuthenticatedChain.auxiliary

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaInterpolation.zero_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaInterpolation.zero_mod

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaInterpolation.one_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaInterpolation.one_basis

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaInterpolation.combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaInterpolation.combine

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaInterpolation.Express.change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaInterpolation.Express.change

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaInterpolation.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaInterpolation.block

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaInterpolation.translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaInterpolation.translate

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaInterpolation.monomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaInterpolation.monomial

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaInterpolation.weighted_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaInterpolation.weighted_term

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaInterpolation.scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaInterpolation.scale

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaInterpolation.kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaInterpolation.kernel

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaInterpolation.pack_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaInterpolation.pack_ne

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaInterpolation.pack_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaInterpolation.pack_weight

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaInterpolation.solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaInterpolation.solution

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaInterpolation.quartic_interpolant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaInterpolation.quartic_interpolant

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaAgreement.join_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaAgreement.join_degree

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaAgreement.join_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaAgreement.join_eval

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaAgreement.exact_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaAgreement.exact_hit

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaAgreement.common_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaAgreement.common_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaAgreement.shrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaAgreement.shrink

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaAgreement.curves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaAgreement.curves

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaAgreement.sheets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaAgreement.sheets

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaGeometry.is_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaGeometry.is_curve

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaGeometry.prime_surface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaGeometry.prime_surface

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaGeometry.surface_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaGeometry.surface_cover

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaGeometry.test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaGeometry.test

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaGeometry.stage_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaGeometry.stage_cover

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaGeometry.ordinary_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaGeometry.ordinary_test

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaGeometry.ordinary_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaGeometry.ordinary_cover

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaCounting.project_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaCounting.project_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaCounting.cost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaCounting.cost_le

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaCounting.quartic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaCounting.quartic

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaCounting.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaCounting.checked

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaCounting.auxiliary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaCounting.auxiliary

/-- info: 'FormalProof4FHE.HasteBoots.WhirStoppedCache.inspect_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStoppedCache.inspect_replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirStoppedCache.unseen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStoppedCache.unseen

/-- info: 'FormalProof4FHE.HasteBoots.WhirStoppedCache.safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStoppedCache.safe

/-- info: 'FormalProof4FHE.HasteBoots.WhirStoppedCache.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStoppedCache.charge

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaTransfer.unbatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaTransfer.unbatch

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaTransfer.dot_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaTransfer.dot_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaTransfer.filter_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaTransfer.filter_size

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaTransfer.good_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaTransfer.good_count

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaTransfer.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaTransfer.transfer

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaTransfer.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaTransfer.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaTransfer.charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaTransfer.charged

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaTransfer.grouped_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaTransfer.grouped_link

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaTransfer.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaTransfer.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaBase.fixed_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaBase.fixed_coeff

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaBase.fixed_decode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaBase.fixed_decode

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaBase.generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaBase.generator

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaBase.lift_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaBase.lift_fixed

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaBase.down' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaBase.down

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaBase.grouped_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaBase.grouped_base

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaBase.extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaBase.extract

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaBase.matrix_opened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaBase.matrix_opened

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaBase.opened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaBase.opened

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaBase.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaBase.checked

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaBase.Packet.opened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaBase.Packet.opened

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaBase.authenticated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaBase.authenticated

/-- info: 'FormalProof4FHE.HasteBoots.WhirBetaCandidates.traps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBetaCandidates.traps

/-- info: 'FormalProof4FHE.HasteBoots.WhirBetaCandidates.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBetaCandidates.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirBetaCandidates.different' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBetaCandidates.different

/-- info: 'FormalProof4FHE.HasteBoots.WhirBetaCandidates.separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBetaCandidates.separate

/-- info: 'FormalProof4FHE.HasteBoots.WhirBetaCandidates.member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBetaCandidates.member

/-- info: 'FormalProof4FHE.HasteBoots.WhirBetaCandidates.row_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBetaCandidates.row_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirBetaCandidates.matrix_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBetaCandidates.matrix_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirBetaCandidates.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBetaCandidates.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirBetaCandidates.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBetaCandidates.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirBetaCandidates.charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBetaCandidates.charged

/-- info: 'FormalProof4FHE.HasteBoots.WhirCacheAgreement.resolve_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCacheAgreement.resolve_same

/-- info: 'FormalProof4FHE.HasteBoots.WhirCacheAgreement.frozen_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCacheAgreement.frozen_same

/-- info: 'FormalProof4FHE.HasteBoots.WhirCacheAgreement.word_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCacheAgreement.word_same

/-- info: 'FormalProof4FHE.HasteBoots.WhirCacheAgreement.descriptor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCacheAgreement.descriptor

/-- info: 'FormalProof4FHE.HasteBoots.WhirCacheAgreement.extends_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCacheAgreement.extends_final

/-- info: 'FormalProof4FHE.HasteBoots.WhirCacheAgreement.cut_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCacheAgreement.cut_hit

/-- info: 'FormalProof4FHE.HasteBoots.WhirCacheAgreement.probe_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCacheAgreement.probe_prefix

/-- info: 'FormalProof4FHE.HasteBoots.WhirCacheAgreement.protect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCacheAgreement.protect

/-- info: 'FormalProof4FHE.HasteBoots.WhirCacheAgreement.four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCacheAgreement.four

/-- info: 'FormalProof4FHE.HasteBoots.WhirCacheAgreement.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCacheAgreement.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirBatchBridge.project_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBatchBridge.project_same

/-- info: 'FormalProof4FHE.HasteBoots.WhirBatchBridge.base_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBatchBridge.base_same

/-- info: 'FormalProof4FHE.HasteBoots.WhirBatchBridge.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBatchBridge.same

/-- info: 'FormalProof4FHE.HasteBoots.WhirBatchBridge.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBatchBridge.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWeights.eval_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWeights.eval_append

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWeights.fits_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWeights.fits_append

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWeights.fits_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWeights.fits_scaled

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWeights.fits_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWeights.fits_block

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWeights.fits_joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWeights.fits_joined

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWeights.fits_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWeights.fits_le

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWeights.outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWeights.outside

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWeights.dense_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWeights.dense_eval

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWeights.lane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWeights.lane

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWeights.install_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWeights.install_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWeights.install_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWeights.install_eval

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWeights.layout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWeights.layout

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWeights.packed_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWeights.packed_eval

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWeights.folded_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWeights.folded_eval

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWeights.aux_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWeights.aux_eval

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWeights.gate_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWeights.gate_eval

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWeights.matrix_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWeights.matrix_range

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWeights.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWeights.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirLedgerCandidates.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLedgerCandidates.covers

/-- info: 'FormalProof4FHE.HasteBoots.WhirLedgerCandidates.paired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLedgerCandidates.paired

/-- info: 'FormalProof4FHE.HasteBoots.WhirLedgerCandidates.sum_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLedgerCandidates.sum_tests

/-- info: 'FormalProof4FHE.HasteBoots.WhirLedgerCandidates.pair_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLedgerCandidates.pair_card

/-- info: 'FormalProof4FHE.HasteBoots.WhirLedgerCandidates.pair_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLedgerCandidates.pair_count

/-- info: 'FormalProof4FHE.HasteBoots.WhirLedgerCandidates.exclude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLedgerCandidates.exclude

/-- info: 'FormalProof4FHE.HasteBoots.WhirLedgerCandidates.consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLedgerCandidates.consistent

/-- info: 'FormalProof4FHE.HasteBoots.WhirLedgerCandidates.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLedgerCandidates.charge

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageReplay.shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageReplay.shape

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageReplay.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageReplay.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirLedgerTransfer.early_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLedgerTransfer.early_count

/-- info: 'FormalProof4FHE.HasteBoots.WhirLedgerTransfer.later_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLedgerTransfer.later_count

/-- info: 'FormalProof4FHE.HasteBoots.WhirLedgerTransfer.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLedgerTransfer.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirLedgerTransfer.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLedgerTransfer.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateLayout.rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateLayout.rounds

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateLayout.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateLayout.fits

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateLayout.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateLayout.value

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateLayout.fits_coeffs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateLayout.fits_coeffs

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateLayout.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateLayout.valid

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateLayout.pad_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateLayout.pad_check

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateLayout.concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateLayout.concrete

/-- info: 'FormalProof4FHE.HasteBoots.WhirLedgerPads.decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLedgerPads.decode

/-- info: 'FormalProof4FHE.HasteBoots.WhirLedgerPads.drop_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLedgerPads.drop_zero

/-- info: 'FormalProof4FHE.HasteBoots.WhirLedgerPads.registered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLedgerPads.registered

/-- info: 'FormalProof4FHE.HasteBoots.WhirLedgerPads.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLedgerPads.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirLedgerPads.pads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLedgerPads.pads

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateMask.half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateMask.half

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateMask.moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateMask.moment

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateMask.weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateMask.weights

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateMask.boolean_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateMask.boolean_sum

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateMask.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateMask.initial

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateCubic.const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateCubic.const

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateCubic.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateCubic.mono

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateCubic.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateCubic.add

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateCubic.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateCubic.sub

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateCubic.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateCubic.mul

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateCubic.sums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateCubic.sums

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateCubic.product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateCubic.product

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateCubic.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateCubic.single

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateCubic.table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateCubic.table

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateCubic.linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateCubic.linear

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateCubic.eq_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateCubic.eq_low

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateCubic.weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateCubic.weight

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateCubic.cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateCubic.cubic

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateCubic.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateCubic.symm

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateCubic.multi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateCubic.multi

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateCubic.cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateCubic.cancel

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateCubic.rare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateCubic.rare

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateCubic.select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateCubic.select

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateCubic.inject' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateCubic.inject

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateCubic.at_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateCubic.at_bits

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateCubic.gates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateCubic.gates

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateSteps.prev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateSteps.prev

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateSteps.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateSteps.next

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateSteps.switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateSteps.switch

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateSteps.split_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateSteps.split_sum

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateSteps.endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateSteps.endpoints

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateSteps.low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateSteps.low

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateSteps.countZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateSteps.countZ

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateSteps.countR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateSteps.countR

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateSteps.rewind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateSteps.rewind

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateSteps.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateSteps.full

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateSteps.empty_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateSteps.empty_point

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateSteps.recoverR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateSteps.recoverR

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateSteps.recoverZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateSteps.recoverZ

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateSteps.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateSteps.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateTransfer.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateTransfer.agree

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateTransfer.beforeR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateTransfer.beforeR

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateTransfer.beforeZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateTransfer.beforeZ

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateTransfer.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateTransfer.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateTransfer.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateTransfer.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateReplay.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateReplay.same

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateReplay.back_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateReplay.back_back

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateReplay.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateReplay.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateReplay.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateReplay.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateWire.scalar_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateWire.scalar_size

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateWire.four_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateWire.four_size

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateWire.ordinal_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateWire.ordinal_small

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateWire.sizes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateWire.sizes

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateWire.chunk_array' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateWire.chunk_array

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateWire.read_raw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateWire.read_raw

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateWire.read_scalar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateWire.read_scalar

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateWire.read_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateWire.read_four

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateWire.payload' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateWire.payload

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateWire.read_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateWire.read_poly

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateWire.read_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateWire.read_end

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateWire.read_y' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateWire.read_y

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateLoop.receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateLoop.receipt

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateLoop.stride_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateLoop.stride_pos

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateLoop.order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateLoop.order

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateLoop.lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateLoop.lengths

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateLoop.contained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateLoop.contained

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateLoop.r_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateLoop.r_step

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateLoop.z_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateLoop.z_step

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateLoop.index_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateLoop.index_r

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateLoop.index_z' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateLoop.index_z

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateLoop.recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateLoop.recurrence

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateLoop.r_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateLoop.r_len

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateLoop.z_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateLoop.z_len

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateLoop.last_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateLoop.last_len

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateLoop.truncate_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateLoop.truncate_at

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateLoop.z_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateLoop.z_in

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateLoop.r_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateLoop.r_in

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateLoop.decode_y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateLoop.decode_y

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateLoop.z_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateLoop.z_pre

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateLoop.decode_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateLoop.decode_poly

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateLoop.record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateLoop.record

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateLoop.reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateLoop.reads

/-- info: 'FormalProof4FHE.HasteBoots.WhirGatePlan.from_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGatePlan.from_record

/-- info: 'FormalProof4FHE.HasteBoots.WhirGatePlan.ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGatePlan.ready

/-- info: 'FormalProof4FHE.HasteBoots.WhirGatePlan.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGatePlan.ordered

/-- info: 'FormalProof4FHE.HasteBoots.WhirGatePlan.four_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGatePlan.four_tail

/-- info: 'FormalProof4FHE.HasteBoots.WhirGatePlan.known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGatePlan.known

/-- info: 'FormalProof4FHE.HasteBoots.WhirGatePlan.restored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGatePlan.restored

/-- info: 'FormalProof4FHE.HasteBoots.WhirGatePlan.original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGatePlan.original

/-- info: 'FormalProof4FHE.HasteBoots.WhirGatePlan.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGatePlan.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxWire.lengths' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxWire.lengths

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxWire.decode_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxWire.decode_tail

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxWire.lin_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxWire.lin_length

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxWire.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxWire.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxWire.fold_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxWire.fold_length

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxWire.beta_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxWire.beta_length

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxWire.mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxWire.mid

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxWire.pre_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxWire.pre_beta

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxWire.leB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxWire.leB

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxWire.leC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxWire.leC

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxWire.project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxWire.project

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxWire.other_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxWire.other_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxWire.data_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxWire.data_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxWire.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxWire.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxMask.read_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxMask.read_root

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxMask.read_claim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxMask.read_claim

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxMask.parsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxMask.parsed

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxMask.opened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxMask.opened

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxMask.protect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxMask.protect

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxMask.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxMask.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirGroupSlots.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGroupSlots.keep

/-- info: 'FormalProof4FHE.HasteBoots.WhirGroupSlots.added' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGroupSlots.added

/-- info: 'FormalProof4FHE.HasteBoots.WhirGroupSlots.valid_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGroupSlots.valid_owner

/-- info: 'FormalProof4FHE.HasteBoots.WhirGroupSlots.invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGroupSlots.invariant

/-- info: 'FormalProof4FHE.HasteBoots.WhirGroupSlots.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGroupSlots.complete

/-- info: 'FormalProof4FHE.HasteBoots.WhirGroupSlots.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGroupSlots.selected

/-- info: 'FormalProof4FHE.HasteBoots.WhirGroupSlots.reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGroupSlots.reverse

/-- info: 'FormalProof4FHE.HasteBoots.WhirGroupSlots.width_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGroupSlots.width_le

/-- info: 'FormalProof4FHE.HasteBoots.WhirGroupSlots.tree' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGroupSlots.tree

/-- info: 'FormalProof4FHE.HasteBoots.WhirGroupSlots.bound_to' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGroupSlots.bound_to

/-- info: 'FormalProof4FHE.HasteBoots.WhirGroupSlots.authenticated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGroupSlots.authenticated

/-- info: 'FormalProof4FHE.HasteBoots.WhirInstanceFrame.count_byte' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInstanceFrame.count_byte

/-- info: 'FormalProof4FHE.HasteBoots.WhirInstanceFrame.small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInstanceFrame.small

/-- info: 'FormalProof4FHE.HasteBoots.WhirInstanceFrame.code_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInstanceFrame.code_inj

/-- info: 'FormalProof4FHE.HasteBoots.WhirInstanceFrame.digest_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInstanceFrame.digest_len

/-- info: 'FormalProof4FHE.HasteBoots.WhirInstanceFrame.digest_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInstanceFrame.digest_inj

/-- info: 'FormalProof4FHE.HasteBoots.WhirInstanceFrame.short_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInstanceFrame.short_len

/-- info: 'FormalProof4FHE.HasteBoots.WhirInstanceFrame.short_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInstanceFrame.short_inj

/-- info: 'FormalProof4FHE.HasteBoots.WhirInstanceFrame.slot_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInstanceFrame.slot_le

/-- info: 'FormalProof4FHE.HasteBoots.WhirInstanceFrame.payload_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInstanceFrame.payload_len

/-- info: 'FormalProof4FHE.HasteBoots.WhirInstanceFrame.inject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInstanceFrame.inject

/-- info: 'FormalProof4FHE.HasteBoots.WhirInstanceFrame.weighted_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInstanceFrame.weighted_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirInstanceFrame.snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInstanceFrame.snoc

/-- info: 'FormalProof4FHE.HasteBoots.WhirInstanceFrame.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInstanceFrame.initial

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpeningRows.packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpeningRows.packed

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpeningRows.folded_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpeningRows.folded_mask

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpeningRows.mix_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpeningRows.mix_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpeningRows.sampled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpeningRows.sampled

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpeningRows.linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpeningRows.linked

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpeningRows.update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpeningRows.update

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpeningRows.connects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpeningRows.connects

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpeningRows.ext_connects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpeningRows.ext_connects

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedPath.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedPath.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedPath.mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedPath.mid

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedPath.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedPath.finish

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedPath.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedPath.first

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedPath.chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedPath.chain

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharedPath.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharedPath.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirFinalWeights.in_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFinalWeights.in_place

/-- info: 'FormalProof4FHE.HasteBoots.WhirFinalWeights.compact_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFinalWeights.compact_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirFinalWeights.expanded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFinalWeights.expanded

/-- info: 'FormalProof4FHE.HasteBoots.WhirFinalWeights.propagate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFinalWeights.propagate_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirFinalWeights.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFinalWeights.transport

/-- info: 'FormalProof4FHE.HasteBoots.WhirFinalWeights.points_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFinalWeights.points_sum

/-- info: 'FormalProof4FHE.HasteBoots.WhirFinalWeights.joined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFinalWeights.joined

/-- info: 'FormalProof4FHE.HasteBoots.WhirFinalWeights.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFinalWeights.next

/-- info: 'FormalProof4FHE.HasteBoots.WhirFinalWeights.carry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFinalWeights.carry

/-- info: 'FormalProof4FHE.HasteBoots.WhirFinalWeights.reconstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFinalWeights.reconstruction

/-- info: 'FormalProof4FHE.HasteBoots.WhirFinalWeights.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFinalWeights.accepted

/-- info: 'FormalProof4FHE.HasteBoots.WhirPublicRounds.decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPublicRounds.decode

/-- info: 'FormalProof4FHE.HasteBoots.WhirPublicRounds.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPublicRounds.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirPublicRounds.block_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPublicRounds.block_ok

/-- info: 'FormalProof4FHE.HasteBoots.WhirPublicRounds.execute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPublicRounds.execute

/-- info: 'FormalProof4FHE.HasteBoots.WhirFinalPath.middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFinalPath.middle

/-- info: 'FormalProof4FHE.HasteBoots.WhirFinalPath.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFinalPath.first

/-- info: 'FormalProof4FHE.HasteBoots.WhirFinalPath.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFinalPath.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirFinalPath.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFinalPath.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirFinalPath.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFinalPath.square

/-- info: 'FormalProof4FHE.HasteBoots.WhirFinalPath.scheduled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFinalPath.scheduled

/-- info: 'FormalProof4FHE.HasteBoots.WhirClaimWords.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirClaimWords.value

/-- info: 'FormalProof4FHE.HasteBoots.WhirClaimWords.restore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirClaimWords.restore

/-- info: 'FormalProof4FHE.HasteBoots.WhirClaimWords.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirClaimWords.decoded

/-- info: 'FormalProof4FHE.HasteBoots.WhirClaimWords.computed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirClaimWords.computed

/-- info: 'FormalProof4FHE.HasteBoots.WhirClaimWords.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirClaimWords.complete

/-- info: 'FormalProof4FHE.HasteBoots.WhirClaimWords.scheduled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirClaimWords.scheduled

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedOrder.prediction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedOrder.prediction

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedOrder.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedOrder.unique

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedOrder.order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedOrder.order

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxFork.finish_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxFork.finish_valid

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxFork.concat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxFork.concat

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxFork.parsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxFork.parsed

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxFork.injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxFork.injective

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxFork.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxFork.decoded

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxFork.quoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxFork.quoted

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxFork.actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxFork.actual

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxFork.child_header' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxFork.child_header

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxFork.cached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxFork.cached

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxFork.prefix_key' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxFork.prefix_key

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxFork.bind_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxFork.bind_parent

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxFork.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxFork.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirForkCache.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForkCache.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirForkCache.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForkCache.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirForkBridge.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForkBridge.charge

/-- info: 'FormalProof4FHE.HasteBoots.WhirForkBridge.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForkBridge.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirForkGates.extend' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForkGates.extend

/-- info: 'FormalProof4FHE.HasteBoots.WhirForkGates.ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForkGates.ledger

/-- info: 'FormalProof4FHE.HasteBoots.WhirForkGates.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForkGates.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirForkGates.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForkGates.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirForkPath.child_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForkPath.child_size

/-- info: 'FormalProof4FHE.HasteBoots.WhirForkPath.gates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForkPath.gates

/-- info: 'FormalProof4FHE.HasteBoots.WhirForkPath.wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForkPath.wire

/-- info: 'FormalProof4FHE.HasteBoots.WhirForkPath.scheduled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForkPath.scheduled

/-- info: 'FormalProof4FHE.HasteBoots.WhirForkExecution.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForkExecution.split

/-- info: 'FormalProof4FHE.HasteBoots.WhirForkExecution.returned' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForkExecution.returned

/-- info: 'FormalProof4FHE.HasteBoots.WhirForkExecution.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForkExecution.checked

/-- info: 'FormalProof4FHE.HasteBoots.WhirForkExecution.sampled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForkExecution.sampled

/-- info: 'FormalProof4FHE.HasteBoots.WhirForkExecution.loop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForkExecution.loop_ok

/-- info: 'FormalProof4FHE.HasteBoots.WhirForkExecution.gate_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForkExecution.gate_ok

/-- info: 'FormalProof4FHE.HasteBoots.WhirForkVerifier.started' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForkVerifier.started

/-- info: 'FormalProof4FHE.HasteBoots.WhirForkVerifier.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForkVerifier.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirForkVerifier.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForkVerifier.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirForkVerifier.completed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForkVerifier.completed

/-- info: 'FormalProof4FHE.HasteBoots.WhirForkVerifier.segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForkVerifier.segment

/-- info: 'FormalProof4FHE.HasteBoots.WhirForkVerifier.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForkVerifier.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiplicity.fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiplicity.fit

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiplicity.entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiplicity.entries

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiplicity.opening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiplicity.opening

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiplicity.emitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiplicity.emitted

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiplicity.group_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiplicity.group_sum

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiplicity.weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiplicity.weighted

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiplicity.balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiplicity.balance

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiplicity.equation_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiplicity.equation_fits

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiplicity.diagonals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiplicity.diagonals

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiplicity.linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiplicity.linked

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiplicity.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiplicity.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiplicity.shifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiplicity.shifted

/-- info: 'FormalProof4FHE.HasteBoots.WhirMultiplicity.entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMultiplicity.entry

/-- info: 'FormalProof4FHE.HasteBoots.WhirDeltaGroups.regroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDeltaGroups.regroup

/-- info: 'FormalProof4FHE.HasteBoots.WhirDeltaGroups.vanishes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDeltaGroups.vanishes

/-- info: 'FormalProof4FHE.HasteBoots.WhirDeltaGroups.separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDeltaGroups.separate

/-- info: 'FormalProof4FHE.HasteBoots.WhirDeltaGroups.change_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDeltaGroups.change_delta

/-- info: 'FormalProof4FHE.HasteBoots.WhirDeltaGroups.small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDeltaGroups.small

/-- info: 'FormalProof4FHE.HasteBoots.WhirDeltaGroups.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDeltaGroups.covers

/-- info: 'FormalProof4FHE.HasteBoots.WhirDeltaGroups.extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDeltaGroups.extract

/-- info: 'FormalProof4FHE.HasteBoots.WhirDeltaParent.valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDeltaParent.valid

/-- info: 'FormalProof4FHE.HasteBoots.WhirDeltaParent.parsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDeltaParent.parsed

/-- info: 'FormalProof4FHE.HasteBoots.WhirDeltaParent.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDeltaParent.unique

/-- info: 'FormalProof4FHE.HasteBoots.WhirDeltaParent.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDeltaParent.decoded

/-- info: 'FormalProof4FHE.HasteBoots.WhirDeltaParent.quoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDeltaParent.quoted

/-- info: 'FormalProof4FHE.HasteBoots.WhirDeltaParent.actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDeltaParent.actual

/-- info: 'FormalProof4FHE.HasteBoots.WhirDeltaParent.child_header' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDeltaParent.child_header

/-- info: 'FormalProof4FHE.HasteBoots.WhirDeltaParent.cached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDeltaParent.cached

/-- info: 'FormalProof4FHE.HasteBoots.WhirDeltaParent.bind_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDeltaParent.bind_parent

/-- info: 'FormalProof4FHE.HasteBoots.WhirDeltaTransfer.protect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDeltaTransfer.protect

/-- info: 'FormalProof4FHE.HasteBoots.WhirDeltaTransfer.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDeltaTransfer.same

/-- info: 'FormalProof4FHE.HasteBoots.WhirDeltaTransfer.capped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDeltaTransfer.capped

/-- info: 'FormalProof4FHE.HasteBoots.WhirDeltaTransfer.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDeltaTransfer.count

/-- info: 'FormalProof4FHE.HasteBoots.WhirDeltaTransfer.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDeltaTransfer.charge

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupGroups.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupGroups.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupGroups.held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupGroups.held

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupGroups.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupGroups.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupWeights.scanned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupWeights.scanned

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupWeights.accumulated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupWeights.accumulated

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupWeights.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupWeights.total

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupWeights.has_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupWeights.has_zero

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupWeights.rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupWeights.rejected

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupWeights.installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupWeights.installed

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupWeights.row_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupWeights.row_add

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupWeights.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupWeights.selected

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupWeights.generated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupWeights.generated

/-- info: 'FormalProof4FHE.HasteBoots.WhirDeltaExecution.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDeltaExecution.recorded

/-- info: 'FormalProof4FHE.HasteBoots.WhirDeltaExecution.ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDeltaExecution.ready

/-- info: 'FormalProof4FHE.HasteBoots.WhirDeltaExecution.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDeltaExecution.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirDeltaExecution.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDeltaExecution.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirDeltaTransfer.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDeltaTransfer.certified

/-- info: 'FormalProof4FHE.HasteBoots.WhirDeltaTransfer.unseen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDeltaTransfer.unseen

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupRetry.position' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupRetry.position

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupRetry.coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupRetry.coordinate

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupRetry.recovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupRetry.recovered

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupRetry.retries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupRetry.retries

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupRetry.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupRetry.decoded

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupTop.slice' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupTop.slice

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupTop.extracted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupTop.extracted

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupTop.cursor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupTop.cursor

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupTop.location' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupTop.location

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupTop.capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupTop.capacity

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupTop.safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupTop.safe

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupLayout.folded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupLayout.folded

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupLayout.distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupLayout.distinct

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupLayout.member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupLayout.member

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupLayout.matched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupLayout.matched

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupLayout.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupLayout.within

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupLayout.unpack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupLayout.unpack

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupLayout.assigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupLayout.assigned

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupLayout.shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupLayout.shared

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupLayout.table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupLayout.table

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupRegistration.slot_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupRegistration.slot_safe

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupRegistration.start_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupRegistration.start_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupRegistration.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupRegistration.stable

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupRegistration.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupRegistration.valid

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupRegistration.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupRegistration.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupRegistration.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupRegistration.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupRegistration.merges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupRegistration.merges

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupRegistration.sum_reps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupRegistration.sum_reps

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupRegistration.group_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupRegistration.group_limit

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupRegistration.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupRegistration.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxBuilder.zeroTerms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxBuilder.zeroTerms

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxBuilder.read_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxBuilder.read_input

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxBuilder.read_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxBuilder.read_cell

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxBuilder.read_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxBuilder.read_constant

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxBuilder.read_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxBuilder.read_add

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxBuilder.read_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxBuilder.read_scale

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxBuilder.read_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxBuilder.read_total

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxBuilder.read_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxBuilder.read_output

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxBuilder.installed_gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxBuilder.installed_gate

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxBuilder.installed_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxBuilder.installed_row

/-- info: 'FormalProof4FHE.HasteBoots.WhirAuxBuilder.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAuxBuilder.holds

/-- info: 'FormalProof4FHE.HasteBoots.WhirTopFraction.fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTopFraction.fraction

/-- info: 'FormalProof4FHE.HasteBoots.WhirTopFraction.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTopFraction.valid

/-- info: 'FormalProof4FHE.HasteBoots.WhirTopFraction.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTopFraction.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirTopFraction.distinct_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTopFraction.distinct_mul

/-- info: 'FormalProof4FHE.HasteBoots.WhirTopFraction.distinct_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTopFraction.distinct_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirTopFraction.regroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTopFraction.regroup

/-- info: 'FormalProof4FHE.HasteBoots.WhirTopFraction.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTopFraction.result

/-- info: 'FormalProof4FHE.HasteBoots.WhirTopCircuit.separate' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTopCircuit.separate

/-- info: 'FormalProof4FHE.HasteBoots.WhirTopCircuit.disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTopCircuit.disjoint

/-- info: 'FormalProof4FHE.HasteBoots.WhirTopCircuit.fractions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTopCircuit.fractions

/-- info: 'FormalProof4FHE.HasteBoots.WhirTopCircuit.groups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTopCircuit.groups

/-- info: 'FormalProof4FHE.HasteBoots.WhirTopCircuit.combined_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTopCircuit.combined_limit

/-- info: 'FormalProof4FHE.HasteBoots.WhirTopCircuit.combine_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTopCircuit.combine_rate

/-- info: 'FormalProof4FHE.HasteBoots.WhirTopCircuit.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTopCircuit.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirTopCircuit.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTopCircuit.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrLayout.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrLayout.step

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrLayout.maskFits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrLayout.maskFits

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrLayout.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrLayout.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrLayout.transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrLayout.transition

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrLayout.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrLayout.ordered

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrLayout.indices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrLayout.indices

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrLayout.positions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrLayout.positions

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrLayout.gateRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrLayout.gateRange

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrLayout.rowRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrLayout.rowRange

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrLayer.read_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrLayer.read_parent

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrLayer.read_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrLayer.read_coeff

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrLayer.read_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrLayer.read_mask

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrLayer.read_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrLayer.read_children

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrLayer.endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrLayer.endpoints

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrCircuit.combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrCircuit.combine

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrCircuit.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrCircuit.split

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrCircuit.middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrCircuit.middle

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrCircuit.allRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrCircuit.allRows

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrCircuit.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrCircuit.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrCircuit.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrCircuit.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrExecution.traced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrExecution.traced

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrExecution.recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrExecution.recurrence

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrExecution.series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrExecution.series

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrExecution.executed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrExecution.executed

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrExecution.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrExecution.checked

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrLink.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrLink.recorded

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrLink.linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrLink.linked

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrLink.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrLink.agreement

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrLink.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrLink.accepted

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrLink.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrLink.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirPulled.read_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPulled.read_base

/-- info: 'FormalProof4FHE.HasteBoots.WhirPulled.read_projected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPulled.read_projected

/-- info: 'FormalProof4FHE.HasteBoots.WhirPulled.read_pulled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPulled.read_pulled

/-- info: 'FormalProof4FHE.HasteBoots.WhirPulled.padding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPulled.padding

/-- info: 'FormalProof4FHE.HasteBoots.WhirPulled.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPulled.same

/-- info: 'FormalProof4FHE.HasteBoots.WhirPulled.projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPulled.projection

/-- info: 'FormalProof4FHE.HasteBoots.WhirPulled.opening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPulled.opening

/-- info: 'FormalProof4FHE.HasteBoots.WhirUsedSources.present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUsedSources.present

/-- info: 'FormalProof4FHE.HasteBoots.WhirUsedSources.same_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUsedSources.same_root

/-- info: 'FormalProof4FHE.HasteBoots.WhirUsedSources.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUsedSources.first

/-- info: 'FormalProof4FHE.HasteBoots.WhirUsedSources.shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUsedSources.shared

/-- info: 'FormalProof4FHE.HasteBoots.WhirUsedSources.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUsedSources.fixed

/-- info: 'FormalProof4FHE.HasteBoots.WhirUsedSources.injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUsedSources.injective

/-- info: 'FormalProof4FHE.HasteBoots.WhirUsedSources.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUsedSources.valid

/-- info: 'FormalProof4FHE.HasteBoots.WhirUsedSources.recovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUsedSources.recovered

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTerminal.layer_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTerminal.layer_point

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTerminal.layer_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTerminal.layer_inputs

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTerminal.emitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTerminal.emitted

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTerminal.folded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTerminal.folded

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTerminal.num' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTerminal.num

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTerminal.den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTerminal.den

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTerminal.authentic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTerminal.authentic

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTerminal.wrong_opening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTerminal.wrong_opening

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTerminal.small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTerminal.small

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTerminal.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTerminal.unique

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTerminal.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTerminal.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirTerminalCircuit.inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTerminalCircuit.inside

/-- info: 'FormalProof4FHE.HasteBoots.WhirTerminalCircuit.injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTerminalCircuit.injective

/-- info: 'FormalProof4FHE.HasteBoots.WhirTerminalCircuit.distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTerminalCircuit.distinct

/-- info: 'FormalProof4FHE.HasteBoots.WhirTerminalCircuit.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTerminalCircuit.bounds

/-- info: 'FormalProof4FHE.HasteBoots.WhirTerminalCircuit.untouched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTerminalCircuit.untouched

/-- info: 'FormalProof4FHE.HasteBoots.WhirTerminalCircuit.installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTerminalCircuit.installed

/-- info: 'FormalProof4FHE.HasteBoots.WhirTerminalCircuit.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTerminalCircuit.terminal

/-- info: 'FormalProof4FHE.HasteBoots.WhirTerminalWire.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTerminalWire.valid

/-- info: 'FormalProof4FHE.HasteBoots.WhirTerminalWire.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTerminalWire.complete

/-- info: 'FormalProof4FHE.HasteBoots.WhirTerminalWire.vector_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTerminalWire.vector_length

/-- info: 'FormalProof4FHE.HasteBoots.WhirTerminalWire.vector_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTerminalWire.vector_inj

/-- info: 'FormalProof4FHE.HasteBoots.WhirTerminalWire.payload_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTerminalWire.payload_inj

/-- info: 'FormalProof4FHE.HasteBoots.WhirTerminalWire.wired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTerminalWire.wired

/-- info: 'FormalProof4FHE.HasteBoots.WhirTerminalWire.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTerminalWire.recorded

/-- info: 'FormalProof4FHE.HasteBoots.WhirTerminalMachine.connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTerminalMachine.connected

/-- info: 'FormalProof4FHE.HasteBoots.WhirTerminalMachine.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTerminalMachine.accepted

/-- info: 'FormalProof4FHE.HasteBoots.WhirTerminalMachine.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTerminalMachine.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftSource.cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftSource.cut

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftSource.merged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftSource.merged

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftSource.aggregate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftSource.aggregate

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftSource.opening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftSource.opening

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftSource.opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftSource.opens

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftSource.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftSource.transfer

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftTerminal.outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftTerminal.outside

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftTerminal.free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftTerminal.free

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftTerminal.free_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftTerminal.free_terminal

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftTerminal.installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftTerminal.installed

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftTerminal.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftTerminal.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftTerminal.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftTerminal.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftPhysical.by_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftPhysical.by_row

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftPhysical.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftPhysical.zero

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftPhysical.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftPhysical.unique

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftPhysical.rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftPhysical.rows

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftPhysical.mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftPhysical.mismatch

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftPhysical.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftPhysical.transfer

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftPhysical.union_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftPhysical.union_count

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftPhysical.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftPhysical.count

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftPhysical.trials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftPhysical.trials

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftPhysical.denominator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftPhysical.denominator

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrRewind.weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrRewind.weights

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrRewind.expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrRewind.expand

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrRewind.select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrRewind.select

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrRewind.linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrRewind.linear

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrRewind.boolean_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrRewind.boolean_node

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrRewind.mix_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrRewind.mix_eval

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrRewind.quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrRewind.quadratic

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrRewind.degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrRewind.degree

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrRewind.rho_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrRewind.rho_count

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrRewind.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrRewind.total

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrRewind.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrRewind.last

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrRewind.rewind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrRewind.rewind

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrRewind.alternate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrRewind.alternate

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrRewind.alpha_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrRewind.alpha_count

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrRewind.unbatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrRewind.unbatch

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrRewind.singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrRewind.singleton

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrRewind.mu_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrRewind.mu_count

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrRewind.unfold_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrRewind.unfold_fold

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrRewind.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrRewind.step

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrRewind.root_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrRewind.root_leaf

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrRewind.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrRewind.branch

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrRewind.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrRewind.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTree.scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTree.scalar

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTree.compress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTree.compress

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTree.den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTree.den

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTree.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTree.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTree.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTree.split

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTree.descend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTree.descend

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTree.fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTree.fraction

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTree.identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTree.identity

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTree.failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTree.failure

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTree.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTree.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTrials.union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTrials.union

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTrials.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTrials.count

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTrials.trials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTrials.trials

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTrials.listed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTrials.listed

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTrials.protect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTrials.protect

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTrials.clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTrials.clean

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTrials.reduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTrials.reduce

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTrials.limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTrials.limit

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTrials.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTrials.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrMemory.bind_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrMemory.bind_parent

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrMemory.protect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrMemory.protect

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrMemory.decreases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrMemory.decreases

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrMemory.settles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrMemory.settles

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrMemory.view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrMemory.view

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrMemory.listed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrMemory.listed

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrSchedule.poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrSchedule.poly

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrSchedule.children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrSchedule.children

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrSchedule.sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrSchedule.sizes

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrSchedule.series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrSchedule.series

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrSchedule.readChildren' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrSchedule.readChildren

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrSchedule.readPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrSchedule.readPoly

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrSchedule.take' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrSchedule.take

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrSchedule.timeline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrSchedule.timeline

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrSchedule.later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrSchedule.later

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrSchedule.monotone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrSchedule.monotone

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrSchedule.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrSchedule.first

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrSchedule.earlier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrSchedule.earlier

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrSchedule.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrSchedule.last

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrSchedule.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrSchedule.next

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrSchedule.folds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrSchedule.folds

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrSchedule.batches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrSchedule.batches

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrSchedule.separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrSchedule.separate

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrSchedule.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrSchedule.unique

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTape.retries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTape.retries

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTape.earlier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTape.earlier

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTape.size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTape.size

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTape.evals' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTape.evals

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTape.origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTape.origin

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTape.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTape.length

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTape.top_evals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTape.top_evals

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTape.slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTape.slice

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTape.previous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTape.previous

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTape.rhos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTape.rhos

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTape.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTape.tail

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTape.coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTape.coords

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTape.batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTape.batch

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTape.leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTape.leaves

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTape.tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTape.tests

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTape.mu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTape.mu

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTape.alpha' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTape.alpha

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrTape.rho' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrTape.rho

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrBooks.picked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrBooks.picked

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrBooks.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrBooks.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrBooks.avoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrBooks.avoid

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrBooks.clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrBooks.clean

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrBooks.freeze' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrBooks.freeze

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrBooks.reduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrBooks.reduce

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrBooks.located' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrBooks.located

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrBooks.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrBooks.both

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrBooks.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrBooks.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrBooks.combined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrBooks.combined

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrBooks.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrBooks.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrBooks.singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrBooks.singleton

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrBooks.lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrBooks.lists

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrBooks.renamed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrBooks.renamed

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrBooks.evaluated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrBooks.evaluated

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrBooks.fixed_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrBooks.fixed_source

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrBooks.representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrBooks.representatives

/-- info: 'FormalProof4FHE.HasteBoots.WhirGkrBooks.cached_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGkrBooks.cached_source

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointList.pack_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointList.pack_inj

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointList.packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointList.packed

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointList.coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointList.coefficient

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointList.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointList.inj

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointList.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointList.value

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointList.close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointList.close

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointList.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointList.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointList.enumerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointList.enumerate

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointList.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointList.covers

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointList.undo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointList.undo

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointList.near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointList.near

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointList.recovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointList.recovered

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointList.main_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointList.main_threshold

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointList.two_branches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointList.two_branches

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointSource.full_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointSource.full_at

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointSource.scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointSource.scalar

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointSource.included' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointSource.included

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointSource.reduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointSource.reduce

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftCache.different' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftCache.different

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftCache.group_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftCache.group_inj

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftCache.bound_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftCache.bound_inj

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftCache.column_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftCache.column_inj

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftCache.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftCache.size

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftCache.root_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftCache.root_safe

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftCache.tree_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftCache.tree_safe

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftCache.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftCache.stable

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftCache.authenticated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftCache.authenticated

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftCache.words_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftCache.words_same

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftCache.sampled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftCache.sampled

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftFreeze.touched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftFreeze.touched

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftFreeze.observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftFreeze.observed

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftFreeze.bind_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftFreeze.bind_parent

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftFreeze.freeze' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftFreeze.freeze

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftFreeze.reduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftFreeze.reduce

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftFreeze.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftFreeze.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftFreeze.threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftFreeze.threshold

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftFreeze.group_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftFreeze.group_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiftFreeze.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiftFreeze.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointBatch.descend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointBatch.descend

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointBatch.decode_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointBatch.decode_lift

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointBatch.degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointBatch.degree

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointBatch.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointBatch.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointBatch.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointBatch.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointBatch.extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointBatch.extract

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointBatch.main_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointBatch.main_sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointBatch.reduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointBatch.reduce

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointBatch.from_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointBatch.from_inner

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointWeights.at_lane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointWeights.at_lane

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointWeights.linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointWeights.linear

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointWeights.consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointWeights.consistent

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointWeights.protect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointWeights.protect

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointWeights.verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointWeights.verify

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointWeights.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointWeights.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointWeights.separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointWeights.separate

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointWeights.protectAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointWeights.protectAt

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageRows.read_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageRows.read_entry

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageRows.exponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageRows.exponent

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageRows.queried_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageRows.queried_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageRows.cross_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageRows.cross_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageRows.aggregate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageRows.aggregate_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageRows.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageRows.one

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageRows.registered_lane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageRows.registered_lane

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageRows.resolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageRows.resolve

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageTrial.protect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageTrial.protect

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageTrial.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageTrial.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageTrial.safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageTrial.safe

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageTrial.verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageTrial.verify

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageTrial.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageTrial.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWire.length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWire.length

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWire.injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWire.injective

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWire.frame_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWire.frame_length

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWire.decode_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWire.decode_frame

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWire.position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWire.position

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWire.installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWire.installed

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWire.parse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWire.parse

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWire.build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWire.build

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWire.registered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWire.registered

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWire.verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWire.verify

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWire.aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWire.aligned

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWire.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWire.fits

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWire.unmasked_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWire.unmasked_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWire.otp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWire.otp

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWire.plan_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWire.plan_row

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageWire.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageWire.finish

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofProgram.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofProgram.recorded

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofProgram.leaves_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofProgram.leaves_ok

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofProgram.level_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofProgram.level_ok

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofProgram.ensured' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofProgram.ensured

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofProgram.rejected' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofProgram.rejected

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofProgram.tree_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofProgram.tree_ok

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofProgram.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofProgram.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofProgram.each_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofProgram.each_ok

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofProgram.binding_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofProgram.binding_ok

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofProgram.prepare_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofProgram.prepare_ok

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofProgram.base_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofProgram.base_ok

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofRounds.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofRounds.result

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofRounds.drawn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofRounds.drawn

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofRounds.auth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofRounds.auth

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofRounds.from_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofRounds.from_slot

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofRounds.compared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofRounds.compared

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofRounds.accumulated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofRounds.accumulated

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofRounds.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofRounds.last

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofRounds.exchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofRounds.exchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofRounds.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofRounds.first

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofRounds.middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofRounds.middle

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofLoop.loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofLoop.loop

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofLoop.block_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofLoop.block_ok

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofLoop.indexed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofLoop.indexed

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofLoop.update_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofLoop.update_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofLoop.segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofLoop.segment

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofLoop.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofLoop.initial

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofLoop.middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofLoop.middle

/-- info: 'FormalProof4FHE.HasteBoots.WhirContinuation.marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirContinuation.marked

/-- info: 'FormalProof4FHE.HasteBoots.WhirContinuation.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirContinuation.run

/-- info: 'FormalProof4FHE.HasteBoots.WhirContinuation.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirContinuation.checked

/-- info: 'FormalProof4FHE.HasteBoots.WhirContinuation.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirContinuation.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirBindingOrder.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBindingOrder.ordered

/-- info: 'FormalProof4FHE.HasteBoots.WhirBindingOrder.before_eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBindingOrder.before_eta

/-- info: 'FormalProof4FHE.HasteBoots.WhirBindingOrder.validated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBindingOrder.validated

/-- info: 'FormalProof4FHE.HasteBoots.WhirBindingOrder.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBindingOrder.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofProgram.positions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofProgram.positions

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofRounds.position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofRounds.position

/-- info: 'FormalProof4FHE.HasteBoots.WhirAlphaPlan.size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAlphaPlan.size

/-- info: 'FormalProof4FHE.HasteBoots.WhirAlphaPlan.reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAlphaPlan.reads

/-- info: 'FormalProof4FHE.HasteBoots.WhirAlphaPlan.ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAlphaPlan.ready

/-- info: 'FormalProof4FHE.HasteBoots.WhirAlphaPlan.earlier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAlphaPlan.earlier

/-- info: 'FormalProof4FHE.HasteBoots.WhirAlphaReader.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAlphaReader.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirAlphaReader.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAlphaReader.extend

/-- info: 'FormalProof4FHE.HasteBoots.WhirAlphaReader.joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAlphaReader.joined

/-- info: 'FormalProof4FHE.HasteBoots.WhirAlphaReader.inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAlphaReader.inputs

/-- info: 'FormalProof4FHE.HasteBoots.WhirAlphaReader.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAlphaReader.block

/-- info: 'FormalProof4FHE.HasteBoots.WhirBlockAccess.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBlockAccess.unique

/-- info: 'FormalProof4FHE.HasteBoots.WhirBlockAccess.prior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBlockAccess.prior

/-- info: 'FormalProof4FHE.HasteBoots.WhirBlockAccess.clip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBlockAccess.clip

/-- info: 'FormalProof4FHE.HasteBoots.WhirBlockAccess.inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBlockAccess.inputs

/-- info: 'FormalProof4FHE.HasteBoots.WhirBlockAccess.bytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBlockAccess.bytes

/-- info: 'FormalProof4FHE.HasteBoots.WhirBlockAccess.point_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBlockAccess.point_prefix

/-- info: 'FormalProof4FHE.HasteBoots.WhirBlockAccess.phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBlockAccess.phase

/-- info: 'FormalProof4FHE.HasteBoots.WhirBoundaryMachine.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBoundaryMachine.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirBoundaryMachine.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBoundaryMachine.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirTotalView.risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTotalView.risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirTotalView.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTotalView.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirTotalView.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTotalView.complete

/-- info: 'FormalProof4FHE.HasteBoots.WhirTotalView.null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTotalView.null

/-- info: 'FormalProof4FHE.HasteBoots.WhirTotalView.exists_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTotalView.exists_sample

/-- info: 'FormalProof4FHE.HasteBoots.WhirTotalView.ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTotalView.ready

/-- info: 'FormalProof4FHE.HasteBoots.WhirTotalView.prefix_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTotalView.prefix_view

/-- info: 'FormalProof4FHE.HasteBoots.WhirViewMachine.seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirViewMachine.seed

/-- info: 'FormalProof4FHE.HasteBoots.WhirViewMachine.jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirViewMachine.jump

/-- info: 'FormalProof4FHE.HasteBoots.WhirViewMachine.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirViewMachine.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirViewMachine.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirViewMachine.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirShiftBytes.suffix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirShiftBytes.suffix

/-- info: 'FormalProof4FHE.HasteBoots.WhirShiftBytes.queries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirShiftBytes.queries

/-- info: 'FormalProof4FHE.HasteBoots.WhirShiftBytes.eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirShiftBytes.eval

/-- info: 'FormalProof4FHE.HasteBoots.WhirShiftBytes.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirShiftBytes.decoded

/-- info: 'FormalProof4FHE.HasteBoots.WhirShiftBytes.completed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirShiftBytes.completed

/-- info: 'FormalProof4FHE.HasteBoots.WhirShiftBytes.state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirShiftBytes.state

/-- info: 'FormalProof4FHE.HasteBoots.WhirShiftBytes.reconstructed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirShiftBytes.reconstructed

/-- info: 'FormalProof4FHE.HasteBoots.WhirShiftMachine.jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirShiftMachine.jump

/-- info: 'FormalProof4FHE.HasteBoots.WhirShiftMachine.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirShiftMachine.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirShiftMachine.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirShiftMachine.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldAnswers.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldAnswers.decoded

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldAnswers.opened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldAnswers.opened

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldAnswers.middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldAnswers.middle

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldAnswers.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldAnswers.first

/-- info: 'FormalProof4FHE.HasteBoots.WhirAnswerCache.collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAnswerCache.collision

/-- info: 'FormalProof4FHE.HasteBoots.WhirAnswerCache.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAnswerCache.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirAnswerCache.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAnswerCache.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirAnswerMachine.supply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAnswerMachine.supply

/-- info: 'FormalProof4FHE.HasteBoots.WhirAnswerMachine.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAnswerMachine.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirAnswerMachine.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAnswerMachine.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirSchedule.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSchedule.length

/-- info: 'FormalProof4FHE.HasteBoots.WhirSchedule.slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSchedule.slots

/-- info: 'FormalProof4FHE.HasteBoots.WhirSchedule.installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSchedule.installed

/-- info: 'FormalProof4FHE.HasteBoots.WhirSchedule.start_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSchedule.start_ok

/-- info: 'FormalProof4FHE.HasteBoots.WhirSchedule.seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSchedule.seed

/-- info: 'FormalProof4FHE.HasteBoots.WhirSchedule.wiring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSchedule.wiring

/-- info: 'FormalProof4FHE.HasteBoots.WhirSchedule.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSchedule.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirSchedule.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSchedule.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceOffsets.encoded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceOffsets.encoded

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceOffsets.bytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceOffsets.bytes

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceOffsets.query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceOffsets.query

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceOffsets.advanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceOffsets.advanced

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceOffsets.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceOffsets.start

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceSchedule.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceSchedule.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceSchedule.program_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceSchedule.program_congr

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceSchedule.same_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceSchedule.same_program

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceSchedule.same_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceSchedule.same_check

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceSchedule.frame_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceSchedule.frame_congr

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceSchedule.same_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceSchedule.same_frame

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceSchedule.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceSchedule.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceLocator.tag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceLocator.tag

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceLocator.marker' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceLocator.marker

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceLocator.beginAt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceLocator.beginAt

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceLocator.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceLocator.advance

/-- info: 'FormalProof4FHE.HasteBoots.WhirDynamicAccess.inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDynamicAccess.inputs

/-- info: 'FormalProof4FHE.HasteBoots.WhirDynamicAccess.phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDynamicAccess.phase

/-- info: 'FormalProof4FHE.HasteBoots.WhirDynamicPlan.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDynamicPlan.point

/-- info: 'FormalProof4FHE.HasteBoots.WhirDynamicPlan.slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDynamicPlan.slots

/-- info: 'FormalProof4FHE.HasteBoots.WhirDynamicPlan.installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDynamicPlan.installed

/-- info: 'FormalProof4FHE.HasteBoots.WhirDynamicPlan.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDynamicPlan.terminal

/-- info: 'FormalProof4FHE.HasteBoots.WhirDynamicPlan.phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDynamicPlan.phase

/-- info: 'FormalProof4FHE.HasteBoots.WhirDynamicSchedule.advanceAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDynamicSchedule.advanceAt

/-- info: 'FormalProof4FHE.HasteBoots.WhirDynamicSchedule.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDynamicSchedule.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirDynamicSchedule.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDynamicSchedule.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirCarry.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCarry.source

/-- info: 'FormalProof4FHE.HasteBoots.WhirCarry.gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCarry.gamma

/-- info: 'FormalProof4FHE.HasteBoots.WhirCarry.init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCarry.init

/-- info: 'FormalProof4FHE.HasteBoots.WhirCarry.draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCarry.draw

/-- info: 'FormalProof4FHE.HasteBoots.WhirCarry.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCarry.transfer

/-- info: 'FormalProof4FHE.HasteBoots.WhirCarrySchedule.connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCarrySchedule.connected

/-- info: 'FormalProof4FHE.HasteBoots.WhirCarrySchedule.drawAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCarrySchedule.drawAt

/-- info: 'FormalProof4FHE.HasteBoots.WhirCarrySchedule.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCarrySchedule.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirCarrySchedule.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCarrySchedule.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirInitialReplay.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInitialReplay.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirInitialReplay.restored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInitialReplay.restored

/-- info: 'FormalProof4FHE.HasteBoots.WhirInitialReplay.endView' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInitialReplay.endView

/-- info: 'FormalProof4FHE.HasteBoots.WhirDigestReads.resolve_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDigestReads.resolve_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirDigestReads.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDigestReads.path

/-- info: 'FormalProof4FHE.HasteBoots.WhirDigestReads.word_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDigestReads.word_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirDigestReads.cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDigestReads.cell

/-- info: 'FormalProof4FHE.HasteBoots.WhirDigestReads.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDigestReads.size

/-- info: 'FormalProof4FHE.HasteBoots.WhirDigestReads.mixed_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDigestReads.mixed_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirDigestReads.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDigestReads.stable

/-- info: 'FormalProof4FHE.HasteBoots.WhirFirstReader.state_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFirstReader.state_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirFirstReader.limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFirstReader.limit

/-- info: 'FormalProof4FHE.HasteBoots.WhirFirstReader.seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFirstReader.seed

/-- info: 'FormalProof4FHE.HasteBoots.WhirFirstReader.select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFirstReader.select

/-- info: 'FormalProof4FHE.HasteBoots.WhirFirstReader.init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFirstReader.init

/-- info: 'FormalProof4FHE.HasteBoots.WhirFirstCache.collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFirstCache.collision

/-- info: 'FormalProof4FHE.HasteBoots.WhirFirstCache.smaller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFirstCache.smaller

/-- info: 'FormalProof4FHE.HasteBoots.WhirFirstCache.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFirstCache.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirFirstCache.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFirstCache.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirFirstCache.protect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFirstCache.protect

/-- info: 'FormalProof4FHE.HasteBoots.WhirFirstCache.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFirstCache.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirFirstMachine.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFirstMachine.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirRootReader.digest_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRootReader.digest_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirRootReader.word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRootReader.word

/-- info: 'FormalProof4FHE.HasteBoots.WhirRootReader.linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRootReader.linked

/-- info: 'FormalProof4FHE.HasteBoots.WhirRootReader.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRootReader.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirRootReader.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRootReader.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirAttemptKey.valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAttemptKey.valid

/-- info: 'FormalProof4FHE.HasteBoots.WhirAttemptKey.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAttemptKey.checked

/-- info: 'FormalProof4FHE.HasteBoots.WhirAttemptKey.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAttemptKey.positive

/-- info: 'FormalProof4FHE.HasteBoots.WhirAttemptKey.align' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAttemptKey.align

/-- info: 'FormalProof4FHE.HasteBoots.WhirAttemptKey.query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAttemptKey.query

/-- info: 'FormalProof4FHE.HasteBoots.WhirAttemptKey.pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAttemptKey.pow

/-- info: 'FormalProof4FHE.HasteBoots.WhirAttemptKey.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAttemptKey.unique

/-- info: 'FormalProof4FHE.HasteBoots.WhirAttemptKey.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAttemptKey.decoded

/-- info: 'FormalProof4FHE.HasteBoots.WhirFirstTouch.touched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFirstTouch.touched

/-- info: 'FormalProof4FHE.HasteBoots.WhirFirstTouch.seen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFirstTouch.seen

/-- info: 'FormalProof4FHE.HasteBoots.WhirFirstTouch.spent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFirstTouch.spent

/-- info: 'FormalProof4FHE.HasteBoots.WhirFirstTouch.key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFirstTouch.key

/-- info: 'FormalProof4FHE.HasteBoots.WhirFirstTouch.picked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFirstTouch.picked

/-- info: 'FormalProof4FHE.HasteBoots.WhirAttemptReceipt.recorded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAttemptReceipt.recorded

/-- info: 'FormalProof4FHE.HasteBoots.WhirAttemptReceipt.restored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAttemptReceipt.restored

/-- info: 'FormalProof4FHE.HasteBoots.WhirAttemptReceipt.read_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAttemptReceipt.read_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirHistoryView.agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHistoryView.agrees

/-- info: 'FormalProof4FHE.HasteBoots.WhirHistoryView.actual' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHistoryView.actual

/-- info: 'FormalProof4FHE.HasteBoots.WhirHistoryView.visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHistoryView.visible

/-- info: 'FormalProof4FHE.HasteBoots.WhirTicketReplay.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTicketReplay.start

/-- info: 'FormalProof4FHE.HasteBoots.WhirTicketReplay.draws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTicketReplay.draws

/-- info: 'FormalProof4FHE.HasteBoots.WhirTicketReplay.details' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTicketReplay.details

/-- info: 'FormalProof4FHE.HasteBoots.WhirTicketReplay.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTicketReplay.cover

/-- info: 'FormalProof4FHE.HasteBoots.WhirTicketReplay.coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTicketReplay.coefficients

/-- info: 'FormalProof4FHE.HasteBoots.WhirTicketReplay.finalInfo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTicketReplay.finalInfo

/-- info: 'FormalProof4FHE.HasteBoots.WhirTicketReplay.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTicketReplay.terminal

/-- info: 'FormalProof4FHE.HasteBoots.WhirAutomatic.inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAutomatic.inputs

/-- info: 'FormalProof4FHE.HasteBoots.WhirAutomatic.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAutomatic.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirHistorySchedule.connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHistorySchedule.connected

/-- info: 'FormalProof4FHE.HasteBoots.WhirHistorySchedule.installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHistorySchedule.installed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHistorySchedule.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHistorySchedule.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirHistorySchedule.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHistorySchedule.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirTicketReplay.alphaView' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTicketReplay.alphaView

/-- info: 'FormalProof4FHE.HasteBoots.WhirTicketReplay.project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTicketReplay.project

/-- info: 'FormalProof4FHE.HasteBoots.WhirTicketReplay.sameAttempt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTicketReplay.sameAttempt

/-- info: 'FormalProof4FHE.HasteBoots.WhirActiveSchedule.initialWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirActiveSchedule.initialWord

/-- info: 'FormalProof4FHE.HasteBoots.WhirActiveSchedule.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirActiveSchedule.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirActiveSchedule.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirActiveSchedule.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirAttemptReceipt.adjacent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAttemptReceipt.adjacent

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedCut.shrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedCut.shrink

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedCut.locate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedCut.locate

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedCut.drawPrefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedCut.drawPrefix

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedCut.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedCut.ordered

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrderedSchedule.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrderedSchedule.split

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrderedSchedule.passed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrderedSchedule.passed

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrderedSchedule.pure' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrderedSchedule.pure

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrderedSchedule.before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrderedSchedule.before

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrderedSchedule.tag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrderedSchedule.tag

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrderedSchedule.alphas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrderedSchedule.alphas

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrderedSchedule.live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrderedSchedule.live

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrderedSchedule.etaSeen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrderedSchedule.etaSeen

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrderedSchedule.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrderedSchedule.complete

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrderedSchedule.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrderedSchedule.tail

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrderedSchedule.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrderedSchedule.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrderedSchedule.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrderedSchedule.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirDecodedReader.extension_of_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDecodedReader.extension_of_on

/-- info: 'FormalProof4FHE.HasteBoots.WhirDecodedReader.linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDecodedReader.linked

/-- info: 'FormalProof4FHE.HasteBoots.WhirDecodedReader.base_of_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDecodedReader.base_of_on

/-- info: 'FormalProof4FHE.HasteBoots.WhirDecodedReader.init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDecodedReader.init

/-- info: 'FormalProof4FHE.HasteBoots.WhirRepresentative.response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRepresentative.response

/-- info: 'FormalProof4FHE.HasteBoots.WhirRepresentative.independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRepresentative.independent

/-- info: 'FormalProof4FHE.HasteBoots.WhirRepresentative.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRepresentative.fixed

/-- info: 'FormalProof4FHE.HasteBoots.WhirRepresentative.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRepresentative.agree

/-- info: 'FormalProof4FHE.HasteBoots.WhirRepresentative.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRepresentative.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirRepresentative.base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRepresentative.base

/-- info: 'FormalProof4FHE.HasteBoots.WhirRepresentative.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRepresentative.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiniteExecution.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiniteExecution.branch

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiniteExecution.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiniteExecution.map

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiniteExecution.runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiniteExecution.runs

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiniteExecution.revealed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiniteExecution.revealed

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiniteExecution.packets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiniteExecution.packets

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiniteExecution.events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiniteExecution.events

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiniteExecution.minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiniteExecution.minimum

/-- info: 'FormalProof4FHE.HasteBoots.WhirReaderRisk.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReaderRisk.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirReaderRisk.determined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReaderRisk.determined

/-- info: 'FormalProof4FHE.HasteBoots.WhirReaderRisk.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReaderRisk.trace

/-- info: 'FormalProof4FHE.HasteBoots.WhirReaderRisk.attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReaderRisk.attained

/-- info: 'FormalProof4FHE.HasteBoots.WhirReaderRisk.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReaderRisk.lower

/-- info: 'FormalProof4FHE.HasteBoots.WhirReaderRisk.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReaderRisk.upper

/-- info: 'FormalProof4FHE.HasteBoots.WhirReaderRisk.avoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReaderRisk.avoid

/-- info: 'FormalProof4FHE.HasteBoots.WhirReaderRisk.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReaderRisk.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirPrefixRisk.localMin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPrefixRisk.localMin

/-- info: 'FormalProof4FHE.HasteBoots.WhirPrefixRisk.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPrefixRisk.cover

/-- info: 'FormalProof4FHE.HasteBoots.WhirPrefixRisk.sum_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPrefixRisk.sum_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirPrefixRisk.measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPrefixRisk.measurable

/-- info: 'FormalProof4FHE.HasteBoots.WhirPrefixRisk.reaches_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPrefixRisk.reaches_measurable

/-- info: 'FormalProof4FHE.HasteBoots.WhirPrefixRisk.failure_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPrefixRisk.failure_measurable

/-- info: 'FormalProof4FHE.HasteBoots.WhirPrefixRisk.score_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPrefixRisk.score_measurable

/-- info: 'FormalProof4FHE.HasteBoots.WhirPrefixRisk.comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPrefixRisk.comparison

/-- info: 'FormalProof4FHE.HasteBoots.WhirPrefixRisk.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPrefixRisk.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirPrefixRisk.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPrefixRisk.unique

/-- info: 'FormalProof4FHE.HasteBoots.WhirPrefixRisk.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPrefixRisk.finite

/-- info: 'FormalProof4FHE.HasteBoots.WhirPrefixRisk.mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPrefixRisk.mass

/-- info: 'FormalProof4FHE.HasteBoots.WhirPrefixRisk.rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPrefixRisk.rate

/-- info: 'FormalProof4FHE.HasteBoots.WhirAttemptReceipt.take_bytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAttemptReceipt.take_bytes

/-- info: 'FormalProof4FHE.HasteBoots.WhirAttemptReceipt.shorter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAttemptReceipt.shorter

/-- info: 'FormalProof4FHE.HasteBoots.WhirAttemptReceipt.unambiguous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAttemptReceipt.unambiguous

/-- info: 'FormalProof4FHE.HasteBoots.WhirAttemptReceipt.direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAttemptReceipt.direct

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedPrefix.includes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedPrefix.includes

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedPrefix.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedPrefix.size

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedPrefix.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedPrefix.bounded

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedPrefix.prediction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedPrefix.prediction

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedPrefix.collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedPrefix.collision

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedPrefix.distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedPrefix.distinct

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedPrefix.earlier_seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedPrefix.earlier_seed

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedPrefix.covered_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedPrefix.covered_match

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedPrefix.identified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedPrefix.identified

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedPrefix.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedPrefix.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedPrefix.available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedPrefix.available

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedPrefix.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedPrefix.full

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedPrefix.hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedPrefix.hash

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedPrefix.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedPrefix.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedPrefix.partial28' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedPrefix.partial28

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedPrefix.full32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedPrefix.full32

/-- info: 'FormalProof4FHE.HasteBoots.WhirScalarEvidence.mapped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScalarEvidence.mapped

/-- info: 'FormalProof4FHE.HasteBoots.WhirScalarEvidence.visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScalarEvidence.visible

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedTiming.drawn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedTiming.drawn

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedTiming.issued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedTiming.issued

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedTiming.found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedTiming.found

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedTiming.timing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedTiming.timing

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedTiming.late_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedTiming.late_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedTiming.rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedTiming.rate

/-- info: 'FormalProof4FHE.HasteBoots.WhirCompletion.mem_keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCompletion.mem_keys

/-- info: 'FormalProof4FHE.HasteBoots.WhirCompletion.truthful_view' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCompletion.truthful_view

/-- info: 'FormalProof4FHE.HasteBoots.WhirCompletion.history_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCompletion.history_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirCompletion.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCompletion.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirCompletion.free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCompletion.free

/-- info: 'FormalProof4FHE.HasteBoots.WhirCompletion.at_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCompletion.at_index

/-- info: 'FormalProof4FHE.HasteBoots.WhirCompletion.strip_pool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCompletion.strip_pool

/-- info: 'FormalProof4FHE.HasteBoots.WhirScalarPool.last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScalarPool.last

/-- info: 'FormalProof4FHE.HasteBoots.WhirScalarPool.request' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScalarPool.request

/-- info: 'FormalProof4FHE.HasteBoots.WhirScalarPool.separate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScalarPool.separate

/-- info: 'FormalProof4FHE.HasteBoots.WhirScalarPool.coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScalarPool.coordinate

/-- info: 'FormalProof4FHE.HasteBoots.WhirScalarPool.collected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScalarPool.collected

/-- info: 'FormalProof4FHE.HasteBoots.WhirScalarPool.sampled_again' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScalarPool.sampled_again

/-- info: 'FormalProof4FHE.HasteBoots.WhirFoldTransfer.finite_trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFoldTransfer.finite_trial

/-- info: 'FormalProof4FHE.HasteBoots.WhirHistoryView.pooled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHistoryView.pooled

/-- info: 'FormalProof4FHE.HasteBoots.WhirTicketReplay.replayed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTicketReplay.replayed

/-- info: 'FormalProof4FHE.HasteBoots.WhirTicketReplay.stripped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTicketReplay.stripped

/-- info: 'FormalProof4FHE.HasteBoots.WhirTicketReplay.sufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTicketReplay.sufficient

/-- info: 'FormalProof4FHE.HasteBoots.WhirTicketReplay.sufficient_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTicketReplay.sufficient_last

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedTiming.domain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedTiming.domain

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedTiming.full32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedTiming.full32

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeedTiming.sum_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeedTiming.sum_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirConcreteDomain.tower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirConcreteDomain.tower

/-- info: 'FormalProof4FHE.HasteBoots.WhirConcreteDomain.literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirConcreteDomain.literal

/-- info: 'FormalProof4FHE.HasteBoots.WhirConcreteDomain.primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirConcreteDomain.primitive

/-- info: 'FormalProof4FHE.HasteBoots.WhirConcreteDomain.half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirConcreteDomain.half

/-- info: 'FormalProof4FHE.HasteBoots.WhirConcreteDomain.shifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirConcreteDomain.shifted

/-- info: 'FormalProof4FHE.HasteBoots.WhirConcreteDomain.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirConcreteDomain.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeAudit.bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeAudit.bind

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeAudit.pure' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeAudit.pure

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeAudit.unique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeAudit.unique

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeAudit.required' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeAudit.required

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeAudit.collected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeAudit.collected

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeAudit.accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeAudit.accepts

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeAudit.aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeAudit.aligned

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeAudit.agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeAudit.agrees

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeAudit.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeAudit.finish

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeAudit.linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeAudit.linked

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeAudit.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeAudit.complete

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeAudit.preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeAudit.preserves

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeAudit.reflects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeAudit.reflects

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeAudit.finish_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeAudit.finish_on

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeAudit.link_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeAudit.link_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeAudit.replay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeAudit.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeAudit.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeAudit.transfer

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeAudit.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeAudit.stable

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeCases.included' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeCases.included

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeCases.includes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeCases.includes

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeCases.byte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeCases.byte

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeCases.filled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeCases.filled

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeCases.truthful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeCases.truthful

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeCases.success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeCases.success

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeCases.realized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeCases.realized

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeCases.exact_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeCases.exact_link

/-- info: 'FormalProof4FHE.HasteBoots.WhirCheckedMachine.linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCheckedMachine.linked

/-- info: 'FormalProof4FHE.HasteBoots.WhirCheckedMachine.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCheckedMachine.certified

/-- info: 'FormalProof4FHE.HasteBoots.WhirCheckedMachine.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCheckedMachine.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeReplay.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeReplay.append

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeReplay.silent' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeReplay.silent

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeReplay.inspection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeReplay.inspection

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeReplay.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeReplay.same

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeReplay.overhead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeReplay.overhead

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeReplay.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeReplay.budget

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeReplay.footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeReplay.footprint

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeReplay.observed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeReplay.observed

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeReplay.local_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeReplay.local_result

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeReplay.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeReplay.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupRegistration.monitored' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupRegistration.monitored

/-- info: 'FormalProof4FHE.HasteBoots.WhirLookupRegistration.released' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLookupRegistration.released

/-- info: 'FormalProof4FHE.HasteBoots.WhirLocalMachine.condition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLocalMachine.condition

/-- info: 'FormalProof4FHE.HasteBoots.WhirLocalMachine.linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLocalMachine.linked

/-- info: 'FormalProof4FHE.HasteBoots.WhirLocalMachine.execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLocalMachine.execution

/-- info: 'FormalProof4FHE.HasteBoots.WhirLocalMachine.same_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLocalMachine.same_calls

/-- info: 'FormalProof4FHE.HasteBoots.WhirLocalMachine.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLocalMachine.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirPrefixCongruence.prefix_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPrefixCongruence.prefix_data

/-- info: 'FormalProof4FHE.HasteBoots.WhirPrefixCongruence.done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPrefixCongruence.done

/-- info: 'FormalProof4FHE.HasteBoots.WhirPrefixCongruence.logs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPrefixCongruence.logs

/-- info: 'FormalProof4FHE.HasteBoots.WhirPrefixCongruence.first_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPrefixCongruence.first_same

/-- info: 'FormalProof4FHE.HasteBoots.WhirPrefixCongruence.cache_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPrefixCongruence.cache_same

/-- info: 'FormalProof4FHE.HasteBoots.WhirPrefixCongruence.cut_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPrefixCongruence.cut_le

/-- info: 'FormalProof4FHE.HasteBoots.WhirPrefixCongruence.frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPrefixCongruence.frozen

/-- info: 'FormalProof4FHE.HasteBoots.WhirMachineTransfer.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMachineTransfer.same

/-- info: 'FormalProof4FHE.HasteBoots.WhirMachineTransfer.no_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMachineTransfer.no_loss

/-- info: 'FormalProof4FHE.HasteBoots.WhirMachineTransfer.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMachineTransfer.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirLossMass.same_history' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLossMass.same_history

/-- info: 'FormalProof4FHE.HasteBoots.WhirLossMass.weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLossMass.weight

/-- info: 'FormalProof4FHE.HasteBoots.WhirLossMass.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLossMass.total

/-- info: 'FormalProof4FHE.HasteBoots.WhirLossMass.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLossMass.stable

/-- info: 'FormalProof4FHE.HasteBoots.WhirLossMass.exact_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLossMass.exact_mass

/-- info: 'FormalProof4FHE.HasteBoots.WhirLossMass.zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLossMass.zero_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirPacketMass.extend_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPacketMass.extend_mem

/-- info: 'FormalProof4FHE.HasteBoots.WhirPacketMass.completed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPacketMass.completed

/-- info: 'FormalProof4FHE.HasteBoots.WhirPacketMass.restore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPacketMass.restore

/-- info: 'FormalProof4FHE.HasteBoots.WhirPacketMass.present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPacketMass.present

/-- info: 'FormalProof4FHE.HasteBoots.WhirPacketMass.mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPacketMass.mass

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiniteReader.cost_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiniteReader.cost_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiniteReader.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiniteReader.lower

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiniteReader.best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiniteReader.best

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiniteReader.comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiniteReader.comparison

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiniteReader.included' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiniteReader.included

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiniteReader.expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiniteReader.expansion

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiniteReader.improves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiniteReader.improves

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiniteReader.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiniteReader.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirFiniteReader.timing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFiniteReader.timing

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointReader.exact_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointReader.exact_charge

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointReader.witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointReader.witness

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointReader.improves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointReader.improves

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointReader.attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointReader.attained

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointReader.certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointReader.certificate

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointReader.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointReader.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointReader.timing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointReader.timing

/-- info: 'FormalProof4FHE.HasteBoots.WhirRankedQueries.insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRankedQueries.insert

/-- info: 'FormalProof4FHE.HasteBoots.WhirRankedQueries.invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRankedQueries.invariant

/-- info: 'FormalProof4FHE.HasteBoots.WhirRankedQueries.sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRankedQueries.sorted

/-- info: 'FormalProof4FHE.HasteBoots.WhirRankedQueries.compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRankedQueries.compact

/-- info: 'FormalProof4FHE.HasteBoots.WhirRankedQueries.packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRankedQueries.packed

/-- info: 'FormalProof4FHE.HasteBoots.WhirRankedQueries.rank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRankedQueries.rank

/-- info: 'FormalProof4FHE.HasteBoots.WhirRankedQueries.gather' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRankedQueries.gather

/-- info: 'FormalProof4FHE.HasteBoots.WhirRankedQueries.rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRankedQueries.rows

/-- info: 'FormalProof4FHE.HasteBoots.WhirRankedQueries.extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRankedQueries.extension

/-- info: 'FormalProof4FHE.HasteBoots.WhirRankedQueries.profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRankedQueries.profile

/-- info: 'FormalProof4FHE.HasteBoots.WhirRankedQueries.key_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRankedQueries.key_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirRankedQueries.decode_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRankedQueries.decode_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirRankedQueries.compact_sort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRankedQueries.compact_sort

/-- info: 'FormalProof4FHE.HasteBoots.WhirRankedQueries.ordered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRankedQueries.ordered

/-- info: 'FormalProof4FHE.HasteBoots.WhirRankedQueries.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRankedQueries.correct

/-- info: 'FormalProof4FHE.HasteBoots.WhirRankedQueries.found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRankedQueries.found

/-- info: 'FormalProof4FHE.HasteBoots.WhirRankedQueries.shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRankedQueries.shift

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpeningPayload.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpeningPayload.accepted

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpeningPayload.encode_decode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpeningPayload.encode_decode

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpeningPayload.decode_encode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpeningPayload.decode_encode

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpeningPayload.typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpeningPayload.typed

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpeningPayload.shape_encode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpeningPayload.shape_encode

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpeningPayload.valid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpeningPayload.valid_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpeningPayload.encode_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpeningPayload.encode_inj

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpeningPayload.injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpeningPayload.injective

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpeningPayload.accepted_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpeningPayload.accepted_rows

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpeningPayload.read_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpeningPayload.read_rows

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpeningPayload.read_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpeningPayload.read_extension

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpeningPayload.slice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpeningPayload.slice

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpeningPayload.mask_lane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpeningPayload.mask_lane

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpeningPayload.parsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpeningPayload.parsed

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpeningPayload.parse_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpeningPayload.parse_payload

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpeningPayload.parse_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpeningPayload.parse_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpeningPayload.base_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpeningPayload.base_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpeningPayload.ext_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpeningPayload.ext_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofBytes.scalar_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofBytes.scalar_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofBytes.poly_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofBytes.poly_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofBytes.read_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofBytes.read_prefix

/-- info: 'FormalProof4FHE.HasteBoots.WhirProofBytes.exact_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProofBytes.exact_read

/-- info: 'FormalProof4FHE.HasteBoots.WhirWireRecovery.paths_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWireRecovery.paths_out

/-- info: 'FormalProof4FHE.HasteBoots.WhirWireRecovery.paths_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWireRecovery.paths_in

/-- info: 'FormalProof4FHE.HasteBoots.WhirWireRecovery.fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWireRecovery.fits

/-- info: 'FormalProof4FHE.HasteBoots.WhirWireRecovery.recover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWireRecovery.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirWireRecovery.inverse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWireRecovery.inverse

/-- info: 'FormalProof4FHE.HasteBoots.WhirWireRecovery.injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWireRecovery.injective

/-- info: 'FormalProof4FHE.HasteBoots.WhirWireRecovery.roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWireRecovery.roundtrip

/-- info: 'FormalProof4FHE.HasteBoots.WhirWireRecovery.canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWireRecovery.canonical

/-- info: 'FormalProof4FHE.HasteBoots.WhirWireRecovery.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWireRecovery.unique

/-- info: 'FormalProof4FHE.HasteBoots.WhirWireBounds.group_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWireBounds.group_size

/-- info: 'FormalProof4FHE.HasteBoots.WhirWireBounds.level_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWireBounds.level_size

/-- info: 'FormalProof4FHE.HasteBoots.WhirWireBounds.tree_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWireBounds.tree_size

/-- info: 'FormalProof4FHE.HasteBoots.WhirWireBounds.sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWireBounds.sizes

/-- info: 'FormalProof4FHE.HasteBoots.WhirWireBounds.extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWireBounds.extension

/-- info: 'FormalProof4FHE.HasteBoots.WhirWireBounds.keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWireBounds.keys

/-- info: 'FormalProof4FHE.HasteBoots.WhirWireBounds.prepared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWireBounds.prepared

/-- info: 'FormalProof4FHE.HasteBoots.WhirWireBounds.base_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWireBounds.base_size

/-- info: 'FormalProof4FHE.HasteBoots.WhirWireBounds.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWireBounds.accepted

/-- info: 'FormalProof4FHE.HasteBoots.WhirWireBounds.representable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWireBounds.representable

/-- info: 'FormalProof4FHE.HasteBoots.WhirWireBounds.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWireBounds.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirEnvelope.exact_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEnvelope.exact_read

/-- info: 'FormalProof4FHE.HasteBoots.WhirEnvelope.roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEnvelope.roundtrip

/-- info: 'FormalProof4FHE.HasteBoots.WhirEnvelope.canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEnvelope.canonical

/-- info: 'FormalProof4FHE.HasteBoots.WhirEnvelope.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEnvelope.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirEnvelope.gateBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEnvelope.gateBound

/-- info: 'FormalProof4FHE.HasteBoots.WhirEnvelope.readFor_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEnvelope.readFor_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirEnvelope.parent_machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEnvelope.parent_machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirKeyCache.locate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirKeyCache.locate

/-- info: 'FormalProof4FHE.HasteBoots.WhirKeyCache.protect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirKeyCache.protect

/-- info: 'FormalProof4FHE.HasteBoots.WhirKeyCache.parent_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirKeyCache.parent_same

/-- info: 'FormalProof4FHE.HasteBoots.WhirKeyCache.parents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirKeyCache.parents

/-- info: 'FormalProof4FHE.HasteBoots.WhirKeyCache.extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirKeyCache.extension

/-- info: 'FormalProof4FHE.HasteBoots.WhirKeyCache.simultaneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirKeyCache.simultaneous

/-- info: 'FormalProof4FHE.HasteBoots.WhirKeyCache.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirKeyCache.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirKeyCache.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirKeyCache.same

/-- info: 'FormalProof4FHE.HasteBoots.WhirKeyCache.stability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirKeyCache.stability

/-- info: 'FormalProof4FHE.HasteBoots.WhirKeyCache.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirKeyCache.charge

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalOod.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalOod.count

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalOod.collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalOod.collision

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalOod.binds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalOod.binds

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalOod.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalOod.unique

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalOod.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalOod.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalOod.round_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalOod.round_ok

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalOod.continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalOod.continuation

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalTrace.point_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalTrace.point_at

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalTrace.parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalTrace.parts

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalTrace.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalTrace.correct

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalTrace.ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalTrace.ready

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalTrace.frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalTrace.frozen

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalTrace.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalTrace.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalFold.sequential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalFold.sequential

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalFold.adaptive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalFold.adaptive

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalFold.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalFold.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalFold.stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalFold.stage

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalFold.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalFold.block

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalMachine.messages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalMachine.messages

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalMachine.eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalMachine.eta

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalMachine.subkey' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalMachine.subkey

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalMachine.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalMachine.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalMachine.folds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalMachine.folds

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalMachine.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalMachine.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalMachine.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalMachine.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalTrial.locate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalTrial.locate

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalTrial.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalTrial.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalTrial.unseen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalTrial.unseen

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalTrial.free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalTrial.free

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalTrial.trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalTrial.trial

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalTrial.threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalTrial.threshold

/-- info: 'FormalProof4FHE.HasteBoots.WhirTrialReplay.prior' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTrialReplay.prior

/-- info: 'FormalProof4FHE.HasteBoots.WhirTrialReplay.input' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTrialReplay.input

/-- info: 'FormalProof4FHE.HasteBoots.WhirTrialReplay.minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTrialReplay.minimum

/-- info: 'FormalProof4FHE.HasteBoots.WhirTrialReplay.identify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTrialReplay.identify

/-- info: 'FormalProof4FHE.HasteBoots.WhirTrialReplay.stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTrialReplay.stopped

/-- info: 'FormalProof4FHE.HasteBoots.WhirTrialReplay.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTrialReplay.covered

/-- info: 'FormalProof4FHE.HasteBoots.WhirTrialBuilder.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTrialBuilder.sub

/-- info: 'FormalProof4FHE.HasteBoots.WhirTrialBuilder.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTrialBuilder.cover

/-- info: 'FormalProof4FHE.HasteBoots.WhirTrialBuilder.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTrialBuilder.terminal

/-- info: 'FormalProof4FHE.HasteBoots.WhirTrialCoverage.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTrialCoverage.finish

/-- info: 'FormalProof4FHE.HasteBoots.WhirTrialCoverage.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTrialCoverage.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalQueries.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalQueries.nonneg

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalQueries.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalQueries.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalQueries.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalQueries.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalQueries.pulled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalQueries.pulled

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalQueries.overhead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalQueries.overhead

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalQueries.detailed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalQueries.detailed

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalQueries.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalQueries.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalPull.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalPull.valid

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalPull.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalPull.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalPull.opened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalPull.opened

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalPull.middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalPull.middle

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalPull.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalPull.first

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalPull.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalPull.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalBack.shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalBack.shape

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalBack.reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalBack.reverse

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalBack.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalBack.block

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalBack.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalBack.transport

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalBack.weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalBack.weight

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalBack.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalBack.correct

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalBack.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalBack.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalAlpha.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalAlpha.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalAlpha.clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalAlpha.clean

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalAlpha.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalAlpha.charge

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalGamma.reconstruct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalGamma.reconstruct

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalGamma.before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalGamma.before

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalGamma.small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalGamma.small

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalGamma.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalGamma.charge

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalGamma.move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalGamma.move

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalGamma.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalGamma.advance

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalSafety.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalSafety.point

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalSafety.phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalSafety.phase

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalSafety.beginAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalSafety.beginAt

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalSafety.safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalSafety.safe

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalSafety.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalSafety.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalSafety.combined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalSafety.combined

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalSafety.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalSafety.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalExtraction.oldWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalExtraction.oldWord

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalExtraction.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalExtraction.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalVerifier.ledger_limit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalVerifier.ledger_limit

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalVerifier.withStages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalVerifier.withStages

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalVerifier.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalVerifier.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalVerifier.linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalVerifier.linked

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalVerifier.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalVerifier.certified

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalVerifier.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalVerifier.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalVerifier.localMachine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalVerifier.localMachine

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalVerifier.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalVerifier.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalVerifier.localBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalVerifier.localBound

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalStages.protect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalStages.protect

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalStages.extra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalStages.extra

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalStages.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalStages.extend

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalStages.localBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalStages.localBound

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalStages.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalStages.certified

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageExecution.chained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageExecution.chained

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageExecution.receipts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageExecution.receipts

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageLedger.free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageLedger.free

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageLedger.free_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageLedger.free_terminal

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageLedger.installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageLedger.installed

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageLedger.discharged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageLedger.discharged

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAcceptance.support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAcceptance.support

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAcceptance.row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAcceptance.row

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAcceptance.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAcceptance.transfer

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAcceptance.close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAcceptance.close

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAcceptance.combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAcceptance.combine

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAcceptance.localBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAcceptance.localBound

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAcceptance.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAcceptance.certified

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAcceptance.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAcceptance.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAllocation.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAllocation.bounded

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAllocation.matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAllocation.matching

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAllocation.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAllocation.ordered

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAllocation.apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAllocation.apart

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAllocation.beforeLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAllocation.beforeLeft

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAllocation.beforeRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAllocation.beforeRight

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAllocation.between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAllocation.between

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAllocation.separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAllocation.separate

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAllocation.installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAllocation.installed

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAllocation.untouched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAllocation.untouched

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAllocation.retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAllocation.retained

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageReader.parsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageReader.parsed

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageReader.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageReader.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageReader.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageReader.stable

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageReader.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageReader.both

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageReader.combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageReader.combine

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageReader.localBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageReader.localBound

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageReader.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageReader.certified

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageReader.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageReader.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageOffsets.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageOffsets.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageOffsets.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageOffsets.ordered

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageOffsets.rowEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageOffsets.rowEnd

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageOffsets.crossEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageOffsets.crossEnd

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageOffsets.earlierQuery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageOffsets.earlierQuery

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageOffsets.earlierTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageOffsets.earlierTable

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageOffsets.earlierStage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageOffsets.earlierStage

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageOffsets.earlierVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageOffsets.earlierVector

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageOffsets.earlierCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageOffsets.earlierCell

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageOffsets.allocated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageOffsets.allocated

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageOffsets.insideJoined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageOffsets.insideJoined

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageOffsets.inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageOffsets.inside

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageOffsets.pads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageOffsets.pads

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageOffsets.address' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageOffsets.address

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageOffsets.advanced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageOffsets.advanced

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageOffsets.sumLengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageOffsets.sumLengths

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageOffsets.cursor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageOffsets.cursor

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageOffsets.initial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageOffsets.initial

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageOffsets.success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageOffsets.success

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageOffsets.noOverflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageOffsets.noOverflow

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAudit.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAudit.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAudit.calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAudit.calls

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAudit.exactTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAudit.exactTest

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAudit.observations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAudit.observations

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAudit.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAudit.certified

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAudit.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAudit.complete

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAudit.execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAudit.execution

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAudit.preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAudit.preserves

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAudit.localCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAudit.localCheck

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAudit.guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAudit.guarded

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAudit.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAudit.accepted

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAudit.combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAudit.combine

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAudit.localBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAudit.localBound

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAudit.original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAudit.original

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAudit.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAudit.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageAudit.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageAudit.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainFold.wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainFold.wide

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainFold.connect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainFold.connect

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainFold.chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainFold.chain

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainFold.chain_numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainFold.chain_numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainInner.half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainInner.half

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainInner.domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainInner.domain

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainInner.flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainInner.flat

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainInner.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainInner.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainInner.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainInner.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainStages.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainStages.decoded

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainStages.discharge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainStages.discharge

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainStages.bits' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainStages.bits

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainStages.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainStages.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainStages.combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainStages.combine

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainStages.localBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainStages.localBound

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainStages.original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainStages.original

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainStages.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainStages.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilBatch.evalDenom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilBatch.evalDenom

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilBatch.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilBatch.root

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilBatch.exactAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilBatch.exactAt

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilBatch.denomDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilBatch.denomDegree

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilBatch.degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilBatch.degree

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilBatch.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilBatch.count

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilBatch.invert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilBatch.invert

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilBatch.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilBatch.checked

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilBatch.verifyCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilBatch.verifyCount

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilBatch.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilBatch.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilBatch.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilBatch.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilWire.cap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilWire.cap

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilWire.small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilWire.small

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilWire.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilWire.unique

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilWire.cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilWire.cells

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilWire.distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilWire.distinct

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilWire.build_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilWire.build_frame

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilWire.parsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilWire.parsed

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilWire.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilWire.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilWire.address' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilWire.address

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilWire.sampled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilWire.sampled

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilWire.agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilWire.agrees

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilFirst.connects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilFirst.connects

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilFirst.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilFirst.first

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilOffsets.length_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilOffsets.length_chain

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilOffsets.earlier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilOffsets.earlier

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilOffsets.parse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilOffsets.parse

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilOffsets.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilOffsets.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilOffsets.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilOffsets.first

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilAudit.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilAudit.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilAudit.combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilAudit.combine

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilAudit.localBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilAudit.localBound

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilAudit.original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilAudit.original

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilAudit.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilAudit.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainOpenings.middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainOpenings.middle

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainOpenings.compared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainOpenings.compared

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainOpenings.accumulated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainOpenings.accumulated

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainOpenings.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainOpenings.last

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainOpenings.safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainOpenings.safe

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainOpenings.third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainOpenings.third

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainOpenings.final_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainOpenings.final_safe

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainEvidence.chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainEvidence.chain

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilAudit.resizeSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilAudit.resizeSound

/-- info: 'FormalProof4FHE.HasteBoots.WhirVeilAudit.seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVeilAudit.seven

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainColumns.authenticated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainColumns.authenticated

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainColumns.cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainColumns.cells

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainExchange.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainExchange.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainExchange.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainExchange.trace

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainReplay.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainReplay.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainReplay.earlier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainReplay.earlier

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainReplay.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainReplay.block

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainSegment.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainSegment.length

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainSegment.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainSegment.trace

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainChecks.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainChecks.checked

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainChecks.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainChecks.accepted

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainChecks.third_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainChecks.third_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainPath.connects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainPath.connects

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainPath.ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainPath.ends

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainPath.beginRound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainPath.beginRound

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainPath.chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainPath.chain

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainTickets.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainTickets.cover

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainTickets.available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainTickets.available

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainTickets.issued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainTickets.issued

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainTickets.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainTickets.valid

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainTickets.coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainTickets.coefficients

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainTickets.finalCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainTickets.finalCover

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainTickets.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainTickets.terminal

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainLocator.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainLocator.advance

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainLocator.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainLocator.start

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainLocator.batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainLocator.batch

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainRouting.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainRouting.length

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainRouting.select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainRouting.select

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainRouting.lastSelected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainRouting.lastSelected

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainConfigured.independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainConfigured.independent

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainConfigured.proceed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainConfigured.proceed

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainConfigured.beginOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainConfigured.beginOk

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainConfigured.endOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainConfigured.endOk

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainConfigured.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainConfigured.path

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainConfigured.resize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainConfigured.resize

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainConfigured.rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainConfigured.rounds

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainInitial.recovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainInitial.recovered

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainInitial.rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainInitial.rows

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainInitial.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainInitial.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainInitial.init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainInitial.init

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainCache.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainCache.stable

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainCache.ofHistory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainCache.ofHistory

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainCache.ofSparse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainCache.ofSparse

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainCache.atCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainCache.atCut

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainCache.locate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainCache.locate

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainCache.readWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainCache.readWord

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainCache.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainCache.first

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainCache.middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainCache.middle

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainCache.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainCache.last

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainCache.execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainCache.execution

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainCache.rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainCache.rounds

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainCache.sameState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainCache.sameState

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainCache.folded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainCache.folded

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainCarry.decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainCarry.decode

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainCarry.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainCarry.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainCarry.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainCarry.transfer

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainCarry.later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainCarry.later

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainCarry.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainCarry.first

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainReconstruct.independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainReconstruct.independent

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainReconstruct.keepSecond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainReconstruct.keepSecond

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainReconstruct.keepThird' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainReconstruct.keepThird

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainReconstruct.fromCarry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainReconstruct.fromCarry

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainReconstruct.claim1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainReconstruct.claim1

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainReconstruct.claim2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainReconstruct.claim2

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainReconstruct.claim3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainReconstruct.claim3

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainReconstruct.execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainReconstruct.execution

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainReconstruct.chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainReconstruct.chain

/-- info: 'FormalProof4FHE.HasteBoots.WhirReconstructedAudit.combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReconstructedAudit.combine

/-- info: 'FormalProof4FHE.HasteBoots.WhirReconstructedAudit.localBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReconstructedAudit.localBound

/-- info: 'FormalProof4FHE.HasteBoots.WhirReconstructedAudit.original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReconstructedAudit.original

/-- info: 'FormalProof4FHE.HasteBoots.WhirReconstructedAudit.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReconstructedAudit.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainHits.spineSize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainHits.spineSize

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainHits.neededSize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainHits.neededSize

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainHits.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainHits.path

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainHits.ofWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainHits.ofWindow

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainHits.sparse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainHits.sparse

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainHits.selfSafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainHits.selfSafe

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainHits.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainHits.last

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainObserved.middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainObserved.middle

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainObserved.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainObserved.last

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainObserved.chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainObserved.chain

/-- info: 'FormalProof4FHE.HasteBoots.WhirObservedAudit.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirObservedAudit.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirObservedAudit.combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirObservedAudit.combine

/-- info: 'FormalProof4FHE.HasteBoots.WhirObservedAudit.localBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirObservedAudit.localBound

/-- info: 'FormalProof4FHE.HasteBoots.WhirObservedAudit.original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirObservedAudit.original

/-- info: 'FormalProof4FHE.HasteBoots.WhirObservedAudit.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirObservedAudit.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirReaderChoice.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReaderChoice.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirReaderChoice.attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReaderChoice.attained

/-- info: 'FormalProof4FHE.HasteBoots.WhirReaderChoice.optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReaderChoice.optimal

/-- info: 'FormalProof4FHE.HasteBoots.WhirReaderChoice.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReaderChoice.zero

/-- info: 'FormalProof4FHE.HasteBoots.WhirReaderChoice.zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReaderChoice.zero_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainRaw.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainRaw.complete

/-- info: 'FormalProof4FHE.HasteBoots.WhirChosenAudit.combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirChosenAudit.combine

/-- info: 'FormalProof4FHE.HasteBoots.WhirChosenAudit.localBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirChosenAudit.localBound

/-- info: 'FormalProof4FHE.HasteBoots.WhirChosenAudit.original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirChosenAudit.original

/-- info: 'FormalProof4FHE.HasteBoots.WhirChosenAudit.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirChosenAudit.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirLogReplay.passed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLogReplay.passed

/-- info: 'FormalProof4FHE.HasteBoots.WhirLogReplay.transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLogReplay.transition

/-- info: 'FormalProof4FHE.HasteBoots.WhirLogReplay.node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLogReplay.node

/-- info: 'FormalProof4FHE.HasteBoots.WhirLogReplay.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLogReplay.first

/-- info: 'FormalProof4FHE.HasteBoots.WhirLogReplay.middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLogReplay.middle

/-- info: 'FormalProof4FHE.HasteBoots.WhirLogReplay.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLogReplay.last

/-- info: 'FormalProof4FHE.HasteBoots.WhirLogReplay.execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLogReplay.execution

/-- info: 'FormalProof4FHE.HasteBoots.WhirLogReplay.raw_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLogReplay.raw_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirLogReplay.raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLogReplay.raw

/-- info: 'FormalProof4FHE.HasteBoots.WhirExactReader.determined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirExactReader.determined

/-- info: 'FormalProof4FHE.HasteBoots.WhirExactReader.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirExactReader.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirExactReader.exactCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirExactReader.exactCost

/-- info: 'FormalProof4FHE.HasteBoots.WhirExactReader.minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirExactReader.minimum

/-- info: 'FormalProof4FHE.HasteBoots.WhirExactReader.tested_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirExactReader.tested_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirExactReader.threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirExactReader.threshold

/-- info: 'FormalProof4FHE.HasteBoots.WhirExactReader.best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirExactReader.best

/-- info: 'FormalProof4FHE.HasteBoots.WhirReaderBudget.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReaderBudget.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirReaderBudget.enough' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReaderBudget.enough

/-- info: 'FormalProof4FHE.HasteBoots.WhirReaderBudget.combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReaderBudget.combine

/-- info: 'FormalProof4FHE.HasteBoots.WhirReaderBudget.localBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReaderBudget.localBound

/-- info: 'FormalProof4FHE.HasteBoots.WhirReaderBudget.original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReaderBudget.original

/-- info: 'FormalProof4FHE.HasteBoots.WhirReaderBudget.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReaderBudget.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainDemand.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainDemand.first

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainDemand.middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainDemand.middle

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainDemand.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainDemand.last

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainDemand.changeFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainDemand.changeFirst

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainDemand.assemble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainDemand.assemble

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainDemand.requests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainDemand.requests

/-- info: 'FormalProof4FHE.HasteBoots.WhirDemandConflict.reader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDemandConflict.reader

/-- info: 'FormalProof4FHE.HasteBoots.WhirDemandConflict.plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDemandConflict.plan

/-- info: 'FormalProof4FHE.HasteBoots.WhirDemandConflict.serve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDemandConflict.serve

/-- info: 'FormalProof4FHE.HasteBoots.WhirDemandConflict.endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDemandConflict.endpoint

/-- info: 'FormalProof4FHE.HasteBoots.WhirDemandConflict.symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDemandConflict.symmetric

/-- info: 'FormalProof4FHE.HasteBoots.WhirDemandConflict.retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDemandConflict.retained

/-- info: 'FormalProof4FHE.HasteBoots.WhirDemandConflict.loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDemandConflict.loss

/-- info: 'FormalProof4FHE.HasteBoots.WhirDemandConflict.estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDemandConflict.estimate

/-- info: 'FormalProof4FHE.HasteBoots.WhirDemandConflict.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDemandConflict.budget

/-- info: 'FormalProof4FHE.HasteBoots.WhirBlockReader.index' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBlockReader.index

/-- info: 'FormalProof4FHE.HasteBoots.WhirBlockReader.absent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBlockReader.absent

/-- info: 'FormalProof4FHE.HasteBoots.WhirBlockReader.label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBlockReader.label

/-- info: 'FormalProof4FHE.HasteBoots.WhirBlockReader.reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBlockReader.reads

/-- info: 'FormalProof4FHE.HasteBoots.WhirBlockReader.combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBlockReader.combine

/-- info: 'FormalProof4FHE.HasteBoots.WhirBlockReader.necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBlockReader.necessary

/-- info: 'FormalProof4FHE.HasteBoots.WhirBlockReader.plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBlockReader.plan

/-- info: 'FormalProof4FHE.HasteBoots.WhirBlockReader.criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBlockReader.criterion

/-- info: 'FormalProof4FHE.HasteBoots.WhirDemandConflict.anchored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDemandConflict.anchored

/-- info: 'FormalProof4FHE.HasteBoots.WhirDemandConflict.exactAgreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDemandConflict.exactAgreement

/-- info: 'FormalProof4FHE.HasteBoots.WhirDemandConflict.obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDemandConflict.obstruction

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainDemand.characterize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainDemand.characterize

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointCover.greedy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointCover.greedy

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointCover.optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointCover.optimal

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointCover.comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointCover.comparison

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointCover.estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointCover.estimate

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointCover.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointCover.budget

/-- info: 'FormalProof4FHE.HasteBoots.WhirFlexibleCover.possible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFlexibleCover.possible_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirFlexibleCover.feasible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFlexibleCover.feasible_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirFlexibleCover.threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFlexibleCover.threshold

/-- info: 'FormalProof4FHE.HasteBoots.WhirFlexibleCover.minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFlexibleCover.minimum

/-- info: 'FormalProof4FHE.HasteBoots.WhirFlexibleCover.budget_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFlexibleCover.budget_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirFalseOpening.determined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFalseOpening.determined

/-- info: 'FormalProof4FHE.HasteBoots.WhirFalseOpening.observedReplay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFalseOpening.observedReplay

/-- info: 'FormalProof4FHE.HasteBoots.WhirFalseOpening.price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFalseOpening.price

/-- info: 'FormalProof4FHE.HasteBoots.WhirFalseOpening.subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFalseOpening.subset

/-- info: 'FormalProof4FHE.HasteBoots.WhirFalseOpening.exactBad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFalseOpening.exactBad

/-- info: 'FormalProof4FHE.HasteBoots.WhirFalseOpening.exactResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFalseOpening.exactResidual

/-- info: 'FormalProof4FHE.HasteBoots.WhirFalseOpening.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFalseOpening.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirFalseOpening.forget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFalseOpening.forget

/-- info: 'FormalProof4FHE.HasteBoots.WhirFalseOpening.included' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFalseOpening.included

/-- info: 'FormalProof4FHE.HasteBoots.WhirFalseOpening.exactObserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFalseOpening.exactObserved

/-- info: 'FormalProof4FHE.HasteBoots.WhirFalseOpening.partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFalseOpening.partition

/-- info: 'FormalProof4FHE.HasteBoots.WhirFalseOpening.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFalseOpening.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirFalseOpening.relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFalseOpening.relative

/-- info: 'FormalProof4FHE.HasteBoots.WhirRawAudit.combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRawAudit.combine

/-- info: 'FormalProof4FHE.HasteBoots.WhirRawAudit.relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRawAudit.relative

/-- info: 'FormalProof4FHE.HasteBoots.WhirRawAudit.residualBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRawAudit.residualBound

/-- info: 'FormalProof4FHE.HasteBoots.WhirRawAudit.previous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRawAudit.previous

/-- info: 'FormalProof4FHE.HasteBoots.WhirRawAudit.half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRawAudit.half

/-- info: 'FormalProof4FHE.HasteBoots.WhirRawAudit.localBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRawAudit.localBound

/-- info: 'FormalProof4FHE.HasteBoots.WhirRawAudit.original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRawAudit.original

/-- info: 'FormalProof4FHE.HasteBoots.WhirRawAudit.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRawAudit.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirRootRegistration.resolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRootRegistration.resolve

/-- info: 'FormalProof4FHE.HasteBoots.WhirRootRegistration.installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRootRegistration.installed

/-- info: 'FormalProof4FHE.HasteBoots.WhirRegisteredAudit.combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRegisteredAudit.combine

/-- info: 'FormalProof4FHE.HasteBoots.WhirRegisteredAudit.localBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRegisteredAudit.localBound

/-- info: 'FormalProof4FHE.HasteBoots.WhirRegisteredAudit.original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRegisteredAudit.original

/-- info: 'FormalProof4FHE.HasteBoots.WhirRegisteredAudit.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRegisteredAudit.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirUniqueScalar.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUniqueScalar.decoded

/-- info: 'FormalProof4FHE.HasteBoots.WhirUniqueScalar.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUniqueScalar.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirUniqueScalar.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUniqueScalar.certified

/-- info: 'FormalProof4FHE.HasteBoots.WhirUniqueScalar.safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUniqueScalar.safe

/-- info: 'FormalProof4FHE.HasteBoots.WhirUniqueScalar.atCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUniqueScalar.atCut

/-- info: 'FormalProof4FHE.HasteBoots.WhirUniqueScalar.previous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUniqueScalar.previous

/-- info: 'FormalProof4FHE.HasteBoots.WhirUniqueScalar.singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUniqueScalar.singleton

/-- info: 'FormalProof4FHE.HasteBoots.WhirUniqueScalar.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUniqueScalar.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirMuAnchor.appended' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMuAnchor.appended

/-- info: 'FormalProof4FHE.HasteBoots.WhirMuAnchor.extendsChild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMuAnchor.extendsChild

/-- info: 'FormalProof4FHE.HasteBoots.WhirMuAnchor.link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMuAnchor.link

/-- info: 'FormalProof4FHE.HasteBoots.WhirMuGate.calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMuGate.calls

/-- info: 'FormalProof4FHE.HasteBoots.WhirMuGate.exactTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMuGate.exactTest

/-- info: 'FormalProof4FHE.HasteBoots.WhirMuGate.observations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMuGate.observations

/-- info: 'FormalProof4FHE.HasteBoots.WhirMuGate.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMuGate.certified

/-- info: 'FormalProof4FHE.HasteBoots.WhirMuGate.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMuGate.complete

/-- info: 'FormalProof4FHE.HasteBoots.WhirMuGate.execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMuGate.execution

/-- info: 'FormalProof4FHE.HasteBoots.WhirMuGate.preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMuGate.preserves

/-- info: 'FormalProof4FHE.HasteBoots.WhirMuGate.guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMuGate.guarded

/-- info: 'FormalProof4FHE.HasteBoots.WhirMuGate.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMuGate.accepted

/-- info: 'FormalProof4FHE.HasteBoots.WhirMuGate.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMuGate.size

/-- info: 'FormalProof4FHE.HasteBoots.WhirMuGate.search_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMuGate.search_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirMuGate.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMuGate.check_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirMuGate.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMuGate.finite

/-- info: 'FormalProof4FHE.HasteBoots.WhirLinkedAudit.combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLinkedAudit.combine

/-- info: 'FormalProof4FHE.HasteBoots.WhirLinkedAudit.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLinkedAudit.checked

/-- info: 'FormalProof4FHE.HasteBoots.WhirLinkedAudit.localBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLinkedAudit.localBound

/-- info: 'FormalProof4FHE.HasteBoots.WhirLinkedAudit.original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLinkedAudit.original

/-- info: 'FormalProof4FHE.HasteBoots.WhirLinkedAudit.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLinkedAudit.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirLinkedAudit.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLinkedAudit.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirLinkedAudit.relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLinkedAudit.relative

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveMemory.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveMemory.extend

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveMemory.protect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveMemory.protect

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveRows.propagate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveRows.propagate

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveRows.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveRows.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveGamma.two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveGamma.two

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveJoint.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveJoint.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveJoint.main_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveJoint.main_sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveStage.upgrade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveStage.upgrade

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveStage.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveStage.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveStage.resized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveStage.resized

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveStage.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveStage.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveStage.protect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveStage.protect

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveLink.link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveLink.link

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveAudit.combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveAudit.combine

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveAudit.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveAudit.checked

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveAudit.localBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveAudit.localBound

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveAudit.original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveAudit.original

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveAudit.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveAudit.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveAudit.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveAudit.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveAudit.relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveAudit.relative

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowAddress.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowAddress.same

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowAddress.forget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowAddress.forget

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowAddress.exact_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowAddress.exact_range

/-- info: 'FormalProof4FHE.HasteBoots.WhirRowAddress.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRowAddress.agreement

/-- info: 'FormalProof4FHE.HasteBoots.WhirAddressIdentity.prove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAddressIdentity.prove

/-- info: 'FormalProof4FHE.HasteBoots.WhirAddressAudit.combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAddressAudit.combine

/-- info: 'FormalProof4FHE.HasteBoots.WhirAddressAudit.localBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAddressAudit.localBound

/-- info: 'FormalProof4FHE.HasteBoots.WhirAddressAudit.original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAddressAudit.original

/-- info: 'FormalProof4FHE.HasteBoots.WhirAddressAudit.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAddressAudit.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirShortCache.resolve_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirShortCache.resolve_same

/-- info: 'FormalProof4FHE.HasteBoots.WhirShortCache.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirShortCache.path

/-- info: 'FormalProof4FHE.HasteBoots.WhirShortCache.leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirShortCache.leaf

/-- info: 'FormalProof4FHE.HasteBoots.WhirShortCache.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirShortCache.read

/-- info: 'FormalProof4FHE.HasteBoots.WhirShortCache.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirShortCache.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirShortCache.free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirShortCache.free

/-- info: 'FormalProof4FHE.HasteBoots.WhirCacheTrial.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCacheTrial.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirCacheTrial.free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCacheTrial.free

/-- info: 'FormalProof4FHE.HasteBoots.WhirCacheTrial.finite_trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCacheTrial.finite_trial

/-- info: 'FormalProof4FHE.HasteBoots.WhirCacheTrial.trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCacheTrial.trial

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeCache.complete_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeCache.complete_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeCache.match_of_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeCache.match_of_safe

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeCache.protect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeCache.protect

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeCache.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeCache.uniform

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeLength.scalarLength' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeLength.scalarLength

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeLength.tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeLength.tail

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeLength.finish' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeLength.finish

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeLength.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeLength.extend

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeLength.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeLength.initial

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeLength.second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeLength.second

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeLength.third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeLength.third

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeLength.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeLength.last

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeLength.query' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeLength.query

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeLength.round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeLength.round

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeLength.final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeLength.final

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainProbe.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainProbe.point

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainProbe.first_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainProbe.first_local

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainProbe.route_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainProbe.route_local

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainProbe.end_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainProbe.end_local

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainProbe.route_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainProbe.route_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainProbe.end_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainProbe.end_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainProbe.second_plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainProbe.second_plan

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainProbe.third_plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainProbe.third_plan

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainProbe.last_plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainProbe.last_plan

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainProbe.second_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainProbe.second_local

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainProbe.third_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainProbe.third_local

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainProbe.last_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainProbe.last_local

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeSchedule.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeSchedule.charge

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeSchedule.all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeSchedule.all

/-- info: 'FormalProof4FHE.HasteBoots.WhirScalarRoots.constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScalarRoots.constant

/-- info: 'FormalProof4FHE.HasteBoots.WhirScalarRoots.word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScalarRoots.word

/-- info: 'FormalProof4FHE.HasteBoots.WhirScalarRoots.transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScalarRoots.transform

/-- info: 'FormalProof4FHE.HasteBoots.WhirScalarRoots.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScalarRoots.pair

/-- info: 'FormalProof4FHE.HasteBoots.WhirScalarRoots.freeze' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScalarRoots.freeze

/-- info: 'FormalProof4FHE.HasteBoots.WhirScalarRoots.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScalarRoots.fixed

/-- info: 'FormalProof4FHE.HasteBoots.WhirScalarRoots.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScalarRoots.charge

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeUnique.protect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeUnique.protect

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeUnique.all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeUnique.all

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeFold.sequential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeFold.sequential

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeFold.adaptive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeFold.adaptive

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeSumcheck.rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeSumcheck.rounds

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeSumcheck.block_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeSumcheck.block_sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeSumcheck.small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeSumcheck.small

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeSumcheck.shift_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeSumcheck.shift_sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirReaderRoots.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReaderRoots.initial

/-- info: 'FormalProof4FHE.HasteBoots.WhirReaderRoots.attachWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReaderRoots.attachWord

/-- info: 'FormalProof4FHE.HasteBoots.WhirReaderRoots.alpha' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReaderRoots.alpha

/-- info: 'FormalProof4FHE.HasteBoots.WhirReaderRoots.shift_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReaderRoots.shift_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirReaderRoots.gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReaderRoots.gamma

/-- info: 'FormalProof4FHE.HasteBoots.WhirReaderRoots.carry_access' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReaderRoots.carry_access

/-- info: 'FormalProof4FHE.HasteBoots.WhirReaderRoots.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReaderRoots.terminal

/-- info: 'FormalProof4FHE.HasteBoots.WhirScheduleRoots.readOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScheduleRoots.readOne

/-- info: 'FormalProof4FHE.HasteBoots.WhirScheduleRoots.readTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScheduleRoots.readTwo

/-- info: 'FormalProof4FHE.HasteBoots.WhirScheduleRoots.readThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScheduleRoots.readThree

/-- info: 'FormalProof4FHE.HasteBoots.WhirScheduleRoots.firstChecks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScheduleRoots.firstChecks

/-- info: 'FormalProof4FHE.HasteBoots.WhirScheduleRoots.secondAccess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScheduleRoots.secondAccess

/-- info: 'FormalProof4FHE.HasteBoots.WhirScheduleRoots.secondChecks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScheduleRoots.secondChecks

/-- info: 'FormalProof4FHE.HasteBoots.WhirScheduleRoots.thirdAccess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScheduleRoots.thirdAccess

/-- info: 'FormalProof4FHE.HasteBoots.WhirScheduleRoots.thirdChecks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScheduleRoots.thirdChecks

/-- info: 'FormalProof4FHE.HasteBoots.WhirScheduleRoots.lastAccess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScheduleRoots.lastAccess

/-- info: 'FormalProof4FHE.HasteBoots.WhirScheduleRoots.lastChecks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScheduleRoots.lastChecks

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeRound.alpha' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeRound.alpha

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeRound.gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeRound.gamma

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeRound.all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeRound.all

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeChain.connects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeChain.connects

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeChain.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeChain.first

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeChain.beginRound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeChain.beginRound

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeChain.finishRound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeChain.finishRound

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeObserved.middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeObserved.middle

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeObserved.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeObserved.last

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeObserved.chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeObserved.chain

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeBack.connect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeBack.connect

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeBack.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeBack.terminal

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeBack.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeBack.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbePrice.price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbePrice.price

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeNumeric.queries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeNumeric.queries

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeNumeric.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeNumeric.unique

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeNumeric.fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeNumeric.fold

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeNumeric.gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeNumeric.gamma

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeNumeric.rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeNumeric.rounds

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeAudit.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeAudit.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeAudit.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeAudit.budget

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeAudit.localBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeAudit.localBound

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeAudit.original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeAudit.original

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeAudit.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeAudit.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainWire.middle_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainWire.middle_ok

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainWire.last_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainWire.last_ok

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainWire.first_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainWire.first_ok

/-- info: 'FormalProof4FHE.HasteBoots.WhirMainWire.execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMainWire.execution

/-- info: 'FormalProof4FHE.HasteBoots.WhirWirePrelude.ran' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWirePrelude.ran

/-- info: 'FormalProof4FHE.HasteBoots.WhirWirePrelude.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWirePrelude.accepted

/-- info: 'FormalProof4FHE.HasteBoots.WhirWireAudit.release_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWireAudit.release_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirWireAudit.receipts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWireAudit.receipts

/-- info: 'FormalProof4FHE.HasteBoots.WhirWireAudit.command_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWireAudit.command_floor

/-- info: 'FormalProof4FHE.HasteBoots.WhirWireAudit.localBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWireAudit.localBound

/-- info: 'FormalProof4FHE.HasteBoots.WhirLoggedColumns.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLoggedColumns.read

/-- info: 'FormalProof4FHE.HasteBoots.WhirLoggedColumns.resolve_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLoggedColumns.resolve_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirLoggedColumns.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLoggedColumns.path

/-- info: 'FormalProof4FHE.HasteBoots.WhirLoggedColumns.leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLoggedColumns.leaf

/-- info: 'FormalProof4FHE.HasteBoots.WhirLoggedColumns.tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLoggedColumns.tree

/-- info: 'FormalProof4FHE.HasteBoots.WhirLoggedColumns.rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLoggedColumns.rows

/-- info: 'FormalProof4FHE.HasteBoots.WhirLoggedColumns.masks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLoggedColumns.masks

/-- info: 'FormalProof4FHE.HasteBoots.WhirLoggedAudit.filter_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLoggedAudit.filter_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirLoggedAudit.binding_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLoggedAudit.binding_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirLoggedAudit.exact_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLoggedAudit.exact_result

/-- info: 'FormalProof4FHE.HasteBoots.WhirLoggedAudit.localBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLoggedAudit.localBound

/-- info: 'FormalProof4FHE.HasteBoots.WhirLoggedAudit.run_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLoggedAudit.run_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirLoggedAudit.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLoggedAudit.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirDigestFinish.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDigestFinish.count

/-- info: 'FormalProof4FHE.HasteBoots.WhirDigestFinish.empty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDigestFinish.empty_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirDigestFinish.fetch_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDigestFinish.fetch_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirDigestFinish.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDigestFinish.agreement

/-- info: 'FormalProof4FHE.HasteBoots.WhirDigestFinish.exact_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDigestFinish.exact_run

/-- info: 'FormalProof4FHE.HasteBoots.WhirDigestFinish.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDigestFinish.length

/-- info: 'FormalProof4FHE.HasteBoots.WhirFinishedAudit.run_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFinishedAudit.run_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirFinishedAudit.calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFinishedAudit.calls

/-- info: 'FormalProof4FHE.HasteBoots.WhirFinishedAudit.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFinishedAudit.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableSlots.present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableSlots.present

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableSlots.lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableSlots.lt

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableSlots.shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableSlots.shared

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableSlots.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableSlots.complete

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableSlots.found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableSlots.found

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableSlots.member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableSlots.member

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableSlots.at_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableSlots.at_slot

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableSlots.same_tree' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableSlots.same_tree

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableSlots.slot_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableSlots.slot_limit

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableSlots.allocated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableSlots.allocated

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableSlots.reserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableSlots.reserve

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableSlots.exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableSlots.exhausted

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableRows.local_offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableRows.local_offset

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableRows.global_offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableRows.global_offset

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableRows.address' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableRows.address

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableRows.select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableRows.select

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableRows.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableRows.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableRows.by_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableRows.by_table

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableRows.combined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableRows.combined

/-- info: 'FormalProof4FHE.HasteBoots.WhirSlotFlatten.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSlotFlatten.length

/-- info: 'FormalProof4FHE.HasteBoots.WhirSlotFlatten.get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSlotFlatten.get

/-- info: 'FormalProof4FHE.HasteBoots.WhirSlotFlatten.flatten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSlotFlatten.flatten

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableBytes.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableBytes.ordered

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableBytes.flat_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableBytes.flat_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableBytes.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableBytes.size

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableBytes.encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableBytes.encoded

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableProof.same_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableProof.same_table

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableProof.same_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableProof.same_flat

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableProof.hashes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableProof.hashes

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableProof.included' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableProof.included

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableProof.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableProof.covers

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableProof.earliest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableProof.earliest

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableProof.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableProof.unique

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableProof.slot_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableProof.slot_sum

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableProof.table_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableProof.table_limit

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableProof.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableProof.checked

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableProof.exact_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableProof.exact_check

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableWire.parsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableWire.parsed

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableWire.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableWire.check_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableWire.row_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableWire.row_limit

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableAudit.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableAudit.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirSlotScan.conserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSlotScan.conserved

/-- info: 'FormalProof4FHE.HasteBoots.WhirSlotScan.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSlotScan.fits

/-- info: 'FormalProof4FHE.HasteBoots.WhirSlotScan.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSlotScan.accepted

/-- info: 'FormalProof4FHE.HasteBoots.WhirSlotScan.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSlotScan.complete

/-- info: 'FormalProof4FHE.HasteBoots.WhirFlatOpening.position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFlatOpening.position

/-- info: 'FormalProof4FHE.HasteBoots.WhirFlatOpening.width' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFlatOpening.width

/-- info: 'FormalProof4FHE.HasteBoots.WhirFlatOpening.lanes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFlatOpening.lanes

/-- info: 'FormalProof4FHE.HasteBoots.WhirFlatOpening.concatenated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFlatOpening.concatenated

/-- info: 'FormalProof4FHE.HasteBoots.WhirFlatOpening.same_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFlatOpening.same_check

/-- info: 'FormalProof4FHE.HasteBoots.WhirFlatOpening.mask_bytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFlatOpening.mask_bytes

/-- info: 'FormalProof4FHE.HasteBoots.WhirFlatOpening.checked_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFlatOpening.checked_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirFlatOpening.lane_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFlatOpening.lane_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirFlatOpening.weighted_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFlatOpening.weighted_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirFlatOpening.authenticated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFlatOpening.authenticated

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableInput.test_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableInput.test_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirTableInput.compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTableInput.compiled

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputAudit.screened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputAudit.screened

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputAudit.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputAudit.accepted

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputAudit.calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputAudit.calls

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputAudit.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputAudit.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirPlanBudget.exact_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPlanBudget.exact_check

/-- info: 'FormalProof4FHE.HasteBoots.WhirPlanBudget.stage_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPlanBudget.stage_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirPlanBudget.preflight_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPlanBudget.preflight_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirCheckedAudit.run_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCheckedAudit.run_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirCheckedAudit.calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCheckedAudit.calls

/-- info: 'FormalProof4FHE.HasteBoots.WhirCheckedAudit.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCheckedAudit.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirCheckedAudit.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCheckedAudit.unchanged

section
open FormalProof4FHE.HasteBoots.WhirPlanBudget

-- One query, degree three and one additional stage hit the limit exactly.
example : check (2^46) 1 0 1 = true := by decide
example : check (2^46 + 1) 1 0 1 = false := by decide
example : check (2^46) 1 1 1 = false := by decide
example : check 1 0 0 0 = false := by decide
example : check 1 1 0 (2^48 + 1) = false := by decide
example : check 1 (2^64 - 1) (2^64 - 1) 0 = false := by decide

end

/-- info: 'FormalProof4FHE.HasteBoots.WhirGuardedWitness.risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGuardedWitness.risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirLogSelection.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLogSelection.certified

/-- info: 'FormalProof4FHE.HasteBoots.WhirSelectionBias.exact_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSelectionBias.exact_risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirSelectionBias.sharper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSelectionBias.sharper

/-- info: 'FormalProof4FHE.HasteBoots.WhirSelectionBias.risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSelectionBias.risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirSelectionBias.refine_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSelectionBias.refine_failure

section
open FormalProof4FHE.HasteBoots
open InputIndexedOracle OracleProgram WhirLogSelection

-- Read an entire digest and the same stream bytes before returning
-- the fixed case. No disjointness condition is available or required.
example (c : Case) (x : Input) :
    law (WhirLogSelection.failure (.hash x fun _ => .read x 0 64 fun _ => .pure c)) ≤
      1 / 2^80 := by
  apply WhirSelectionBias.stable
  intro r _ w i _ h
  exact h

-- The later phase can depend on the actual case chosen by the first.
example (pick : Program Case) (x : Case → Input) :
    WhirLogSelection.failure (OracleProgram.bind pick fun c =>
      .hash (x c) fun d => .read (List.ofFn d) 0 64 fun _ => .pure c) =
      WhirLogSelection.failure pick := by
  exact WhirSelectionBias.discard pick
    (fun c => .hash (x c) fun d => .read (List.ofFn d) 0 64 fun b => .pure b)

end

/-- info: 'FormalProof4FHE.HasteBoots.WhirSelectionBits.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSelectionBits.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirSelectionBits.low_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSelectionBits.low_bits

/-- info: 'FormalProof4FHE.HasteBoots.WhirSelectorView.result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSelectorView.result

/-- info: 'FormalProof4FHE.HasteBoots.WhirSelectorView.original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSelectorView.original

/-- info: 'FormalProof4FHE.HasteBoots.WhirSelectorView.one_bit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSelectorView.one_bit

section
open FormalProof4FHE.HasteBoots
open InputIndexedOracle OracleProgram WhirLogSelection

-- Read the same 64 bytes twice and choose between arbitrary cases
-- using just the low bit of the first digest byte.
example (x : Input) (a b : Case) :
    law (WhirLogSelection.failure (.hash x fun d => .read x 0 64 fun _ =>
      .pure (if (d 0).val % 2 = 0 then a else b))) ≤ 1 / 2^79 := by
  apply WhirSelectorView.one_bit _ (.inl (x,0))
  intro w
  let c : Coordinate := .inl (x,0)
  change (if (w c).val % 2 = 0 then a else b) =
    (if (WhirSelectorView.project (fun i => if i = c then 1 else 0) w c).val % 2 = 0
      then a else b)
  simp [WhirSelectorView.project,WhirSelectorView.low]

end

/-- info: 'FormalProof4FHE.HasteBoots.WhirSelectionProfile.risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSelectionProfile.risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirSelectionProfile.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSelectionProfile.transfer

/-- info: 'FormalProof4FHE.HasteBoots.WhirSelectionProfile.original_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSelectionProfile.original_average

/-- info: 'FormalProof4FHE.HasteBoots.WhirSelectionProfile.original_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSelectionProfile.original_tail

/-- info: 'FormalProof4FHE.HasteBoots.WhirSelectionProfile.override_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSelectionProfile.override_bound

section
open FormalProof4FHE.HasteBoots
open InputIndexedOracle OracleProgram WhirLogSelection

-- A fixed ten-byte match can enable arbitrary adaptive selection.
-- The exceptional program may query the same stream again.
example (x : Input) (off : ℕ) (needle : Fin 10 → Byte) (c : Case) (extra : Program Case) :
    law (WhirLogSelection.failure
      (WhirSelectionProfile.overrideOn (.pure c) x off needle extra)) ≤ 1 / 2^79 := by
  refine (WhirSelectionProfile.override_bound _ x off needle extra).trans ?_
  have base : law (WhirLogSelection.failure (.pure c)) ≤ 1 / 2^80 := c.risk
  refine (add_le_add base le_rfl).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add]
  norm_num

end

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveSearch.risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveSearch.risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveSearch.guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveSearch.guarded

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveSearch.no_extra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveSearch.no_extra

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveInputs.calibrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveInputs.calibrated

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveInputs.adaptive_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveInputs.adaptive_match

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveInputs.override_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveInputs.override_bound

section
open FormalProof4FHE.HasteBoots
open InputIndexedOracle OracleProgram WhirLogSelection WhirAdaptiveInputs

-- Even a candidate never read by the selector consumes a trial.
example (p : Program Input)
    (len : ∀ l ∈ WhirPreludeCases.logs (record p), l.length ≤ 255) :
    law (passes p 64) ≤ 1 / 2^10 ∧ law (passes p 128) ≤ 1 / 2^9 := by
  obtain ⟨a,b⟩ := calibrated p _ (from_length p 255 len)
  constructor
  · refine a.trans_eq ?_
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num
  · refine b.trans_eq ?_
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num

-- One more byte covers the cost of searching 256 candidate inputs.
example (p : Program Input) (cost : Budget p 256) (off : Input → ℕ)
    (needle : Input → Fin 11 → Byte) (c : Case) (extra : Input → Program Case) :
    law (WhirLogSelection.failure
      (WhirAdaptiveInputs.override p off needle (.pure c) extra)) ≤ 1 / 2^79 := by
  refine (WhirAdaptiveInputs.override_bound p off needle (.pure c) extra 256 cost).trans ?_
  have base : law (WhirLogSelection.failure (.pure c)) ≤ 1 / 2^80 := c.risk
  refine (add_le_add base le_rfl).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add]
  norm_num

end

/-- info: 'FormalProof4FHE.HasteBoots.WhirSearchSurvival.identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSearchSurvival.identity

/-- info: 'FormalProof4FHE.HasteBoots.WhirSearchSurvival.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSearchSurvival.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirSearchSurvival.automatic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSearchSurvival.automatic

/-- info: 'FormalProof4FHE.HasteBoots.WhirSearchWork.work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSearchWork.work

/-- info: 'FormalProof4FHE.HasteBoots.WhirSearchWork.geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSearchWork.geometric

/-- info: 'FormalProof4FHE.HasteBoots.WhirSearchWork.finite_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSearchWork.finite_search

/-- info: 'FormalProof4FHE.HasteBoots.WhirSearchWork.override_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSearchWork.override_bound

section
open FormalProof4FHE.HasteBoots
open InputIndexedOracle OracleProgram WhirAdaptiveInputs WhirSearchWork

-- No external bound on the depth of the program or its number of queries.
example (p : Program Input) (half : 1 / 2 ≤ law (passes p 64)) :
    131072 ≤ WhirSearchSurvival.average (powTest 64) p nominate := by
  have h : law (passes p 64) * 2^18 ≤ WhirSearchSurvival.average (powTest 64) p nominate :=
    work p 18 (.inr rfl)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right half (show (0 : ENNReal) ≤ 2^18 from zero_le)).trans h)
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

end

/-- info: 'FormalProof4FHE.HasteBoots.WhirLifetimeSearch.mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLifetimeSearch.mean

/-- info: 'FormalProof4FHE.HasteBoots.WhirLifetimeSearch.expected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLifetimeSearch.expected

/-- info: 'FormalProof4FHE.HasteBoots.WhirLifetimeSearch.weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLifetimeSearch.weighted

/-- info: 'FormalProof4FHE.HasteBoots.WhirLifetimeSearch.geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLifetimeSearch.geometric

/-- info: 'FormalProof4FHE.HasteBoots.WhirLifetimeGuard.guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLifetimeGuard.guarded

/-- info: 'FormalProof4FHE.HasteBoots.WhirLifetimeGuard.after_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLifetimeGuard.after_return

/-- info: 'FormalProof4FHE.HasteBoots.WhirPowRetries.work_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPowRetries.work_lower

/-- info: 'FormalProof4FHE.HasteBoots.WhirPowRetries.fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPowRetries.fresh

/-- info: 'FormalProof4FHE.HasteBoots.WhirPowRetries.cycle_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPowRetries.cycle_failure

/-- info: 'FormalProof4FHE.HasteBoots.WhirPowRetries.cycle_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPowRetries.cycle_mean

/-- info: 'FormalProof4FHE.HasteBoots.WhirPowRetries.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPowRetries.bounded

/-- info: 'FormalProof4FHE.HasteBoots.WhirPowRetries.adaptive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPowRetries.adaptive

/-- info: 'FormalProof4FHE.HasteBoots.WhirPowRetries.transcript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPowRetries.transcript

section
open FormalProof4FHE.HasteBoots
open InputIndexedOracle WhirPowRetries

-- A single exceptional event covers every 32-byte seed chosen on this tape.
example : law (any_seed 17 50331648) ≤ 1 / 2^128 ∧
    law (any_seed 18 100663296) ≤ 1 / 2^128 :=
  ⟨adaptive 17 (.inl rfl),adaptive 18 (.inr rfl)⟩

-- A positive probability of exhaustion prevents almost-sure completion.
example (s : WhirJointQueries.Seed) :
    0 < law (passed (scan 18 (cycle s)) (.inl 0) 18)ᶜ ∧
    law (passed (scan 18 (cycle s)) (.inl 0) 18)ᶜ ≤ 1 / 2^128 :=
  ⟨positive 18 (.inr rfl) s,negligible 18 (.inr rfl) s⟩

end

/-- info: 'FormalProof4FHE.HasteBoots.WhirGroundQueries.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGroundQueries.valid

/-- info: 'FormalProof4FHE.HasteBoots.WhirGroundQueries.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGroundQueries.complete

/-- info: 'FormalProof4FHE.HasteBoots.WhirGroundQueries.exact_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGroundQueries.exact_failure

/-- info: 'FormalProof4FHE.HasteBoots.WhirGroundLaw.joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGroundLaw.joint

/-- info: 'FormalProof4FHE.HasteBoots.WhirGroundLaw.list_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGroundLaw.list_law

/-- info: 'FormalProof4FHE.HasteBoots.WhirGroundLaw.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGroundLaw.agreement

/-- info: 'FormalProof4FHE.HasteBoots.WhirGroundAgreement.adaptive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGroundAgreement.adaptive

/-- info: 'FormalProof4FHE.HasteBoots.WhirGroundAgreement.cosets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGroundAgreement.cosets

/-- info: 'FormalProof4FHE.HasteBoots.WhirGroundAgreement.far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGroundAgreement.far

section
open FormalProof4FHE.HasteBoots
open InputIndexedOracle NativeTranscript WhirGroundAgreement WhirGroundLaw
open MeasureTheory

private theorem half_domain_bound : ((16 : ℕ) : ENNReal) / 2^5 ≤ 1 / 2 := by
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

-- The winner may select a different half of the domain on every branch.
-- Deduplicating the openings still leaves the full exponent of 128.
example (b q : ℕ) (tr : Transcript) (good : Choice → Finset (Fin (2^5)))
    (cap : ∀ a, (good a).card ≤ 16) :
    law (returned b tr q ∩ {w | ∀ j ∈ (positionsAfter 5 128 b tr q w).mergeSort.dedup,
      j ∈ (good (winner b tr q w)).image Fin.val}) ≤ 1 / 2^128 := by
  refine (cosets 5 128 b tr q (by decide) good (1 / 2) ?_).trans ?_
  · intro a _ _
    exact (ENNReal.div_le_div_right (Nat.cast_le.mpr (cap a)) _).trans half_domain_bound
  · refine (mul_le_mul_of_nonneg_right prob_le_one zero_le).trans ?_
    rw [one_mul,one_div,one_div,ENNReal.inv_pow]

end

/-- info: 'FormalProof4FHE.HasteBoots.WhirPartialQueries.posterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPartialQueries.posterior

/-- info: 'FormalProof4FHE.HasteBoots.WhirPartialQueries.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPartialQueries.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirPartialQueries.exact_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPartialQueries.exact_small

/-- info: 'FormalProof4FHE.HasteBoots.WhirQueryBits.chance_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirQueryBits.chance_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirQueryBits.capped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirQueryBits.capped

/-- info: 'FormalProof4FHE.HasteBoots.WhirQueryBits.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirQueryBits.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirPriorQueries.exact_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPriorQueries.exact_risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirPriorQueries.cost_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPriorQueries.cost_before

/-- info: 'FormalProof4FHE.HasteBoots.WhirPriorQueries.adaptive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPriorQueries.adaptive

/-- info: 'FormalProof4FHE.HasteBoots.WhirPriorQueries.completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPriorQueries.completion

/-- info: 'FormalProof4FHE.HasteBoots.WhirPriorQueries.adaptive_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPriorQueries.adaptive_bits

/-- info: 'FormalProof4FHE.HasteBoots.WhirSequentialQueries.safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSequentialQueries.safe

/-- info: 'FormalProof4FHE.HasteBoots.WhirSequentialQueries.failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSequentialQueries.failure

/-- info: 'FormalProof4FHE.HasteBoots.WhirSequentialQueries.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSequentialQueries.uniform

/-- info: 'FormalProof4FHE.HasteBoots.WhirSequentialQueries.sequential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSequentialQueries.sequential

section
open FormalProof4FHE.HasteBoots
open InputIndexedOracle NativeTranscript ObservationReplay WhirQueryBits

-- Offset 1 exposes only five useful bits of a 13-bit draw.
example (x : Input) (a : Byte) :
    cost 13 [.output x 1 [a]] x (0 : Fin 1) = 5 := by
  have eq : WhirLogSelection.seen [.output x 1 [a]] = {.inl (x,1)} := by
    simp [WhirLogSelection.seen,WhirSharedMachine.view,footprint,coordinates]
  simp [cost,Fin.sum_univ_succ,width,WhirPartialQueries.coord,eq]

-- Offset 2 is already outside the retained mask.
example (x : Input) (a : Byte) :
    cost 13 [.output x 2 [a]] x (0 : Fin 1) = 0 := by
  have eq : WhirLogSelection.seen [.output x 2 [a]] = {.inl (x,2)} := by
    simp [WhirLogSelection.seen,WhirSharedMachine.view,footprint,coordinates]
  simp [cost,Fin.sum_univ_succ,width,WhirPartialQueries.coord,eq]

end

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundSequence.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundSequence.bounded

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundSequence.fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundSequence.fresh

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundCompletion.stopped_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundCompletion.stopped_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundCompletion.simultaneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundCompletion.simultaneous

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundCompletion.compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundCompletion.compare

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundDistribution.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundDistribution.uniform

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundDistribution.exact_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundDistribution.exact_history

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundDistribution.stopped_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundDistribution.stopped_history

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundProduct.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundProduct.step

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundProduct.stopped_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundProduct.stopped_product

section
open FormalProof4FHE.HasteBoots
open InputIndexedOracle NativeTranscript WhirRoundSequence WhirRoundProduct
open WhirRoundCompletion

-- Both rounds can select different sets in response to their prefixes.
example (p : Input) (d : NativeRootMessage.Digest) (a b : Round)
    (ha : rate a ≤ 1 / 2) (hb : rate b ≤ 1 / 2)
    (n : a.count + b.count = 128) :
    law (retainedEvent (((Schedule.begin p d).add a).add b) State.agree) ≤ 1 / 2^128 := by
  refine (stopped_product _).trans ?_
  rw [cost,cost,cost,one_mul]
  refine (mul_le_mul' (pow_le_pow_left₀ zero_le ha a.count)
    (pow_le_pow_left₀ zero_le hb b.count)).trans ?_
  simp only [← pow_add,n,one_div,ENNReal.inv_pow,le_refl]

end

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundCheck.passes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundCheck.passes_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundCheck.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundCheck.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundCheck.small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundCheck.small

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundFold.half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundFold.half

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundFold.card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundFold.card

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundFold.risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundFold.risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundTail.shorter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundTail.shorter

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundTail.sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundTail.sharp

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundGuarantee.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundGuarantee.cover

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundGuarantee.narrow_guarantee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundGuarantee.narrow_guarantee

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundGuarantee.wide_guarantee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundGuarantee.wide_guarantee

section
open FormalProof4FHE.HasteBoots
open WhirRoundFold WhirRoundGuarantee

-- Freeze the four concrete minimum agreement counts used by valid.
example (i : Fin 4) :
    wide i + (2^degreeLog i - 1) + 1 = ![13914,2558,594,567] i := by
  fin_cases i <;> decide +kernel

-- One more corrupt block in any round exceeds its individual 131-bit allowance.
example (i : Fin 4) :
    1 / 2^131 < (((wide i + 1 + (2^degreeLog i - 1) : ℕ) : ℚ) / 2^bits i)^queries i := by
  fin_cases i <;> decide +kernel

end

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundExposure.conditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundExposure.conditional

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundExposure.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundExposure.charge

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundBinding.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundBinding.same

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundBinding.binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundBinding.binding

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundBinding.pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundBinding.pass

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundCertificate.locate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundCertificate.locate

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundCertificate.guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundCertificate.guard

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundCertificate.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundCertificate.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundMachine.narrow_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundMachine.narrow_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundMachine.larger_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundMachine.larger_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundMachine.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundMachine.selected

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundMachine.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundMachine.returned

section
open FormalProof4FHE.HasteBoots
open WhirRoundMachine WhirRoundFold

-- The larger authenticated limits are tight for the 177-bit per-request allocation.
example (i : Fin 4) :
    1 / 2^177 < (((larger i + 1 + (2^degreeLog i - 1) : ℕ) : ℚ) / 2^bits i)^queries i := by
  fin_cases i <;> decide +kernel

-- At the one-in-64 threshold all four rounds are covered simultaneously.
example (i : Fin 4) :
    WhirRoundGuarantee.narrow i + (2^degreeLog i - 1) + 1 = ![8704,1152,192,192] i := by
  fin_cases i <;> decide +kernel

end

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundCertificate.boundAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundCertificate.boundAt

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundProximity.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundProximity.unique

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundProximity.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundProximity.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundProximity.close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundProximity.close

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundProximity.of_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundProximity.of_block

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundRecovery.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundRecovery.one

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundRecovery.current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundRecovery.current

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundRecovery.strengthened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundRecovery.strengthened

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundAllocation.convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundAllocation.convex

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundAllocation.optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundAllocation.optimal

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundTerminal.polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundTerminal.polynomial

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundTerminal.checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundTerminal.checks

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundTerminal.current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundTerminal.current

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundTerminal.strengthened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundTerminal.strengthened

section
open FormalProof4FHE.HasteBoots
open WhirRoundRecovery WhirRoundAllocation

example (i : Fin 4) :
    WhirRoundProximity.minimum i = ![15565,2704,697,745] i := by
  fin_cases i <;> decide +kernel

-- Removing any single query from the candidate schedule breaks this budget.
example (i : Fin 4) :
    1 / 2^128 < budget (fun j => if j = i then tuned j - 1 else tuned j) := by
  by_contra! fit
  have le := optimal _ fit
  fin_cases i <;> revert le <;> decide +kernel

end

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundReceipt.completed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundReceipt.completed

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundReceipt.protect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundReceipt.protect

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundUnpack.tree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundUnpack.tree_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundUnpack.terminalPost_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundUnpack.terminalPost_key

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundUnpack.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundUnpack.last

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundAlpha.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundAlpha.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundFinal.current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundFinal.current

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundFinal.strengthened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundFinal.strengthened

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundFinal.continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundFinal.continuation

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundFinal.concrete_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundFinal.concrete_root

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundCascade.advance_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundCascade.advance_fixed

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundCascade.cascade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundCascade.cascade

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundSources.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundSources.fixed

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundSources.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundSources.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundOrigins.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundOrigins.first

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundOrigins.root_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundOrigins.root_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundOrigins.later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundOrigins.later

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundExecuted.prepared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundExecuted.prepared

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundExecuted.simultaneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundExecuted.simultaneous

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundHistory.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundHistory.fixed

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundHistory.query_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundHistory.query_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundHistory.exposed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundHistory.exposed

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundSampled.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundSampled.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundLinked.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundLinked.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundLinked.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundLinked.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundLinked.current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundLinked.current

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundWitness.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundWitness.unique

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundWitness.certify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundWitness.certify

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundWitness.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundWitness.transfer

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundChain.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundChain.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundChain.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundChain.accepted

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalExtraction.detailed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalExtraction.detailed

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalVerifier.project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalVerifier.project

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalVerifier.joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalVerifier.joint

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalVerifier.jointUnchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalVerifier.jointUnchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalVerifier.jointLocalBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalVerifier.jointLocalBound

/-- info: 'FormalProof4FHE.HasteBoots.WhirTerminalWire.logged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTerminalWire.logged

/-- info: 'FormalProof4FHE.HasteBoots.WhirTerminalWire.from_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTerminalWire.from_log

/-- info: 'FormalProof4FHE.HasteBoots.WhirTerminalMachine.of_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTerminalMachine.of_link

/-- info: 'FormalProof4FHE.HasteBoots.WhirTerminalMachine.logged_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTerminalMachine.logged_connected

/-- info: 'FormalProof4FHE.HasteBoots.WhirTerminalMachine.logged_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirTerminalMachine.logged_accepted

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalVerifier.logged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalVerifier.logged

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeTrace.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeTrace.transfer

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeTrace.change_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeTrace.change_world

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeTrace.apply_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeTrace.apply_good

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeTrace.of_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeTrace.of_link

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeObserved.logged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeObserved.logged

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeObserved.weaker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeObserved.weaker

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeObserved.same_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeObserved.same_calls

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeObserved.subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeObserved.subset

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeObserved.exact_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeObserved.exact_mass

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeObserved.no_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeObserved.no_loss

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeObserved.zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeObserved.zero_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeJoint.guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeJoint.guarded

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeJoint.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeJoint.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeJoint.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeJoint.certified

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeJoint.guardedBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeJoint.guardedBound

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeJoint.unchangedBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeJoint.unchangedBound

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeBranch.strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeBranch.strict

/-- info: 'FormalProof4FHE.HasteBoots.WhirBranchReview.rebuild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBranchReview.rebuild

/-- info: 'FormalProof4FHE.HasteBoots.WhirBranchReview.exact_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBranchReview.exact_trace

/-- info: 'FormalProof4FHE.HasteBoots.WhirBranchReview.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirBranchReview.check_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeReview.review_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeReview.review_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeReview.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeReview.same

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeReview.certify_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeReview.certify_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeReview.failures_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeReview.failures_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeReview.empty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeReview.empty_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirReviewBudget.scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReviewBudget.scale

/-- info: 'FormalProof4FHE.HasteBoots.WhirReviewBudget.fits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReviewBudget.fits_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirReviewBudget.allowance_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReviewBudget.allowance_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirReviewBudget.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReviewBudget.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirReviewBudget.guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReviewBudget.guarded

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageReserve.capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageReserve.capacity

/-- info: 'FormalProof4FHE.HasteBoots.WhirPreludeJoint.localized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPreludeJoint.localized

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageLoss.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageLoss.stable

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageLoss.allowance_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageLoss.allowance_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageLoss.supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageLoss.supported

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageLoss.reviewed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageLoss.reviewed

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageLoss.enforced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageLoss.enforced

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageJoint.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageJoint.extend

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageJoint.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageJoint.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageJoint.reviewed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageJoint.reviewed

/-- info: 'FormalProof4FHE.HasteBoots.WhirAnchorLoss.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAnchorLoss.stable

/-- info: 'FormalProof4FHE.HasteBoots.WhirAnchorLoss.allowance_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAnchorLoss.allowance_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirAnchorLoss.automatic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAnchorLoss.automatic

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeJoint.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeJoint.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeJoint.wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeJoint.wire

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputJoint.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputJoint.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputJoint.by_sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputJoint.by_sizes

/-- info: 'FormalProof4FHE.HasteBoots.WhirChainReplay.redraw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirChainReplay.redraw

/-- info: 'FormalProof4FHE.HasteBoots.WhirChainReplay.middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirChainReplay.middle

/-- info: 'FormalProof4FHE.HasteBoots.WhirChainReplay.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirChainReplay.last

/-- info: 'FormalProof4FHE.HasteBoots.WhirChainReplay.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirChainReplay.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirChainData.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirChainData.stable

/-- info: 'FormalProof4FHE.HasteBoots.WhirDigestClosure.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDigestClosure.cover

/-- info: 'FormalProof4FHE.HasteBoots.WhirDigestClosure.minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDigestClosure.minimal

/-- info: 'FormalProof4FHE.HasteBoots.WhirDigestClosure.calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDigestClosure.calls

/-- info: 'FormalProof4FHE.HasteBoots.WhirDigestClosure.restored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDigestClosure.restored

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointWitness.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointWitness.stable

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointWitness.preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointWitness.preserves

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointWitness.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointWitness.accepted

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointWitness.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointWitness.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointWitness.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointWitness.valid

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointWitness.risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointWitness.risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointWitness.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointWitness.uniform

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointWitness.determined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointWitness.determined

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointWitness.mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointWitness.mass

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointWitness.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointWitness.transfer

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointWitness.guarded_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointWitness.guarded_subset

/-- info: 'FormalProof4FHE.HasteBoots.WhirLogSelection.Case.mode_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLogSelection.Case.mode_subset

/-- info: 'FormalProof4FHE.HasteBoots.WhirLogSelection.Case.mode_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLogSelection.Case.mode_result

/-- info: 'FormalProof4FHE.HasteBoots.WhirLogSelection.Case.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLogSelection.Case.both

/-- info: 'FormalProof4FHE.HasteBoots.WhirLogSelection.joint_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLogSelection.joint_run

/-- info: 'FormalProof4FHE.HasteBoots.WhirLogSelection.both_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLogSelection.both_subset

/-- info: 'FormalProof4FHE.HasteBoots.WhirLogSelection.both_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLogSelection.both_risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirUnrestricted.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUnrestricted.upper

/-- info: 'FormalProof4FHE.HasteBoots.WhirUnrestricted.tested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUnrestricted.tested

/-- info: 'FormalProof4FHE.HasteBoots.WhirUnrestricted.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUnrestricted.step

/-- info: 'FormalProof4FHE.HasteBoots.WhirUnrestricted.calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUnrestricted.calls

/-- info: 'FormalProof4FHE.HasteBoots.WhirUnrestricted.allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUnrestricted.allowed

/-- info: 'FormalProof4FHE.HasteBoots.WhirUnrestricted.found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUnrestricted.found

/-- info: 'FormalProof4FHE.HasteBoots.WhirUnrestricted.attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUnrestricted.attained

/-- info: 'FormalProof4FHE.HasteBoots.WhirUnrestricted.exhaustive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUnrestricted.exhaustive

/-- info: 'FormalProof4FHE.HasteBoots.WhirUnrestricted.measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUnrestricted.measurable

/-- info: 'FormalProof4FHE.HasteBoots.WhirUnrestricted.finite_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUnrestricted.finite_cover

/-- info: 'FormalProof4FHE.HasteBoots.WhirUnrestricted.finite_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUnrestricted.finite_sup

/-- info: 'FormalProof4FHE.HasteBoots.WhirUnrestricted.sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUnrestricted.sharp

/-- info: 'FormalProof4FHE.HasteBoots.WhirUnrestricted.criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUnrestricted.criterion

/-- info: 'FormalProof4FHE.HasteBoots.WhirUnrestricted.witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUnrestricted.witness

/-- info: 'FormalProof4FHE.HasteBoots.WhirUnrestricted.unrestricted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirUnrestricted.unrestricted

/-- info: 'FormalProof4FHE.HasteBoots.WhirSelectionDensity.determined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSelectionDensity.determined

/-- info: 'FormalProof4FHE.HasteBoots.WhirSelectionDensity.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSelectionDensity.cover

/-- info: 'FormalProof4FHE.HasteBoots.WhirSelectionDensity.disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSelectionDensity.disjoint

/-- info: 'FormalProof4FHE.HasteBoots.WhirSelectionDensity.mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSelectionDensity.mass

/-- info: 'FormalProof4FHE.HasteBoots.WhirSelectionDensity.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSelectionDensity.count

/-- info: 'FormalProof4FHE.HasteBoots.WhirSelectionDensity.exact_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSelectionDensity.exact_test

/-- info: 'FormalProof4FHE.HasteBoots.WhirSelectionDensity.violation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSelectionDensity.violation

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageLoss.empty_of_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageLoss.empty_of_supported

/-- info: 'FormalProof4FHE.HasteBoots.WhirStageJoint.priced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStageJoint.priced

/-- info: 'FormalProof4FHE.HasteBoots.WhirAnchorLoss.guarded_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAnchorLoss.guarded_empty

/-- info: 'FormalProof4FHE.HasteBoots.WhirGuardPrice.compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGuardPrice.compact

/-- info: 'FormalProof4FHE.HasteBoots.WhirGuardPrice.queries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGuardPrice.queries

/-- info: 'FormalProof4FHE.HasteBoots.WhirGuardPrice.probes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGuardPrice.probes

/-- info: 'FormalProof4FHE.HasteBoots.WhirGuardPrice.tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGuardPrice.tight

/-- info: 'FormalProof4FHE.HasteBoots.WhirGuardPrice.wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGuardPrice.wide

/-- info: 'FormalProof4FHE.HasteBoots.WhirGuardPrice.weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGuardPrice.weighted

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeJoint.priced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeJoint.priced

/-- info: 'FormalProof4FHE.HasteBoots.WhirProbeJoint.wireAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirProbeJoint.wireAt

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputJoint.priced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputJoint.priced

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointWitness.risk_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointWitness.risk_at

/-- info: 'FormalProof4FHE.HasteBoots.WhirJointWitness.compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirJointWitness.compact

/-- info: 'FormalProof4FHE.HasteBoots.WhirCompactSelection.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCompactSelection.one

/-- info: 'FormalProof4FHE.HasteBoots.WhirCompactSelection.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCompactSelection.both

/-- info: 'FormalProof4FHE.HasteBoots.WhirCompactSelection.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCompactSelection.total

/-- info: 'FormalProof4FHE.HasteBoots.WhirCompactSelection.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCompactSelection.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirCompactSelection.adaptive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCompactSelection.adaptive

/-- info: 'FormalProof4FHE.HasteBoots.WhirCompactSelection.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCompactSelection.covered

/-- info: 'FormalProof4FHE.HasteBoots.WhirCompactSelection.union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCompactSelection.union

/-- info: 'FormalProof4FHE.HasteBoots.WhirCompactSelection.density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCompactSelection.density

/-- info: 'FormalProof4FHE.HasteBoots.WhirCompactSelection.charge_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCompactSelection.charge_small

/-- info: 'FormalProof4FHE.HasteBoots.WhirCompactSelection.mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCompactSelection.mixed

/-- info: 'FormalProof4FHE.HasteBoots.WhirDisclosure.scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDisclosure.scaled

/-- info: 'FormalProof4FHE.HasteBoots.WhirDisclosure.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDisclosure.pair

/-- info: 'FormalProof4FHE.HasteBoots.WhirDisclosure.local_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDisclosure.local_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirDisclosure.low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDisclosure.low

/-- info: 'FormalProof4FHE.HasteBoots.WhirDisclosure.allowance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDisclosure.allowance

/-- info: 'FormalProof4FHE.HasteBoots.WhirDisclosure.branch_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDisclosure.branch_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptivePool.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptivePool.stable

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptivePool.increasing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptivePool.increasing

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptivePool.branch_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptivePool.branch_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptivePool.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptivePool.recorded

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptivePool.partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptivePool.partition

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptivePool.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptivePool.finite

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptivePool.lifetime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptivePool.lifetime

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptivePool.risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptivePool.risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptivePool.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptivePool.certified

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptivePool.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptivePool.tail

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptivePool.low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptivePool.low

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiveSelector.slice_bytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiveSelector.slice_bytes

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiveSelector.footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiveSelector.footprint

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiveSelector.replay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiveSelector.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiveSelector.requests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiveSelector.requests

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiveSelector.release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiveSelector.release

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiveSelector.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiveSelector.certified

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiveSelector.low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiveSelector.low

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiveSelector.single_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiveSelector.single_risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirLiveSelector.comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirLiveSelector.comparison

/-- info: 'FormalProof4FHE.HasteBoots.WhirForcedSelection.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForcedSelection.cover

/-- info: 'FormalProof4FHE.HasteBoots.WhirForcedSelection.measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForcedSelection.measurable

/-- info: 'FormalProof4FHE.HasteBoots.WhirForcedSelection.mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForcedSelection.mass

/-- info: 'FormalProof4FHE.HasteBoots.WhirForcedSelection.condition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForcedSelection.condition

/-- info: 'FormalProof4FHE.HasteBoots.WhirForcedSelection.live_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForcedSelection.live_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirForcedSelection.subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForcedSelection.subset

/-- info: 'FormalProof4FHE.HasteBoots.WhirForcedSelection.expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForcedSelection.expand

/-- info: 'FormalProof4FHE.HasteBoots.WhirForcedSelection.cost_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForcedSelection.cost_measurable

/-- info: 'FormalProof4FHE.HasteBoots.WhirForcedSelection.expectation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForcedSelection.expectation

/-- info: 'FormalProof4FHE.HasteBoots.WhirForcedSelection.exact_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForcedSelection.exact_mass

/-- info: 'FormalProof4FHE.HasteBoots.WhirForcedSelection.residual_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForcedSelection.residual_unique

/-- info: 'FormalProof4FHE.HasteBoots.WhirForcedLifetime.active_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForcedLifetime.active_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirForcedLifetime.increasing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForcedLifetime.increasing

/-- info: 'FormalProof4FHE.HasteBoots.WhirForcedLifetime.sharper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForcedLifetime.sharper

/-- info: 'FormalProof4FHE.HasteBoots.WhirForcedLifetime.exact_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForcedLifetime.exact_risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirForcedLifetime.failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForcedLifetime.failure

/-- info: 'FormalProof4FHE.HasteBoots.WhirForcedLifetime.exact_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForcedLifetime.exact_joint

/-- info: 'FormalProof4FHE.HasteBoots.WhirForcedLifetime.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForcedLifetime.covered

/-- info: 'FormalProof4FHE.HasteBoots.WhirForcedLifetime.expected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForcedLifetime.expected

/-- info: 'FormalProof4FHE.HasteBoots.WhirForcedLifetime.guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirForcedLifetime.guarded

/-- info: 'FormalProof4FHE.HasteBoots.WhirReplayPool.reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReplayPool.reachable

/-- info: 'FormalProof4FHE.HasteBoots.WhirReplayPool.member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReplayPool.member

/-- info: 'FormalProof4FHE.HasteBoots.WhirReplayPool.increasing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReplayPool.increasing

/-- info: 'FormalProof4FHE.HasteBoots.WhirReplayPool.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReplayPool.covers

/-- info: 'FormalProof4FHE.HasteBoots.WhirReplayPool.measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReplayPool.measurable

/-- info: 'FormalProof4FHE.HasteBoots.WhirReplayPool.expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReplayPool.expand

/-- info: 'FormalProof4FHE.HasteBoots.WhirReplayPool.units_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReplayPool.units_measurable

/-- info: 'FormalProof4FHE.HasteBoots.WhirReplayPool.average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReplayPool.average

/-- info: 'FormalProof4FHE.HasteBoots.WhirReplayPool.expected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReplayPool.expected

/-- info: 'FormalProof4FHE.HasteBoots.WhirReplayPool.risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReplayPool.risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirReplayPool.matched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReplayPool.matched

/-- info: 'FormalProof4FHE.HasteBoots.WhirReplayPool.by_logs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReplayPool.by_logs

/-- info: 'FormalProof4FHE.HasteBoots.WhirReplayPool.guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReplayPool.guarded

/-- info: 'FormalProof4FHE.HasteBoots.WhirReplayPool.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReplayPool.stable

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputSwitch.observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputSwitch.observed

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputSwitch.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputSwitch.initial

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputSwitch.restored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputSwitch.restored

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputSwitch.difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputSwitch.difference

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputSwitch.transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputSwitch.transition

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputSwitch.changed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputSwitch.changed

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputSwitch.locate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputSwitch.locate

/-- info: 'FormalProof4FHE.HasteBoots.WhirSwitchLogs.original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSwitchLogs.original

/-- info: 'FormalProof4FHE.HasteBoots.WhirSwitchLogs.preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSwitchLogs.preserves

/-- info: 'FormalProof4FHE.HasteBoots.WhirSwitchLogs.exact_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSwitchLogs.exact_test

/-- info: 'FormalProof4FHE.HasteBoots.WhirSwitchWork.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSwitchWork.cover

/-- info: 'FormalProof4FHE.HasteBoots.WhirSwitchWork.amount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSwitchWork.amount

/-- info: 'FormalProof4FHE.HasteBoots.WhirSwitchWork.prefix_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSwitchWork.prefix_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirSwitchWork.lifetime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSwitchWork.lifetime

/-- info: 'FormalProof4FHE.HasteBoots.WhirSwitchWork.risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSwitchWork.risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirSwitchWork.reads_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSwitchWork.reads_measurable

/-- info: 'FormalProof4FHE.HasteBoots.WhirSwitchWork.by_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSwitchWork.by_inputs

/-- info: 'FormalProof4FHE.HasteBoots.WhirSwitchWork.work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSwitchWork.work

/-- info: 'FormalProof4FHE.HasteBoots.WhirSwitchWork.calibrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSwitchWork.calibrated

/-- info: 'FormalProof4FHE.HasteBoots.WhirSwitchWork.caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSwitchWork.caps

/-- info: 'FormalProof4FHE.HasteBoots.WhirSwitchWork.compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSwitchWork.compact

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputDegree.stream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputDegree.stream

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputDegree.necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputDegree.necessary

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputDegree.inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputDegree.inside

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputDegree.degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputDegree.degree

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputDegree.compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputDegree.compact

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputDegree.computed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputDegree.computed

/-- info: 'FormalProof4FHE.HasteBoots.WhirDegreeWitness.early' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDegreeWitness.early

/-- info: 'FormalProof4FHE.HasteBoots.WhirDegreeWitness.injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDegreeWitness.injective

/-- info: 'FormalProof4FHE.HasteBoots.WhirDegreeWitness.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDegreeWitness.decoded

/-- info: 'FormalProof4FHE.HasteBoots.WhirDegreeWitness.prefix_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDegreeWitness.prefix_same

/-- info: 'FormalProof4FHE.HasteBoots.WhirDegreeWitness.prefix_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDegreeWitness.prefix_diff

/-- info: 'FormalProof4FHE.HasteBoots.WhirDegreeWitness.suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDegreeWitness.suffix

/-- info: 'FormalProof4FHE.HasteBoots.WhirDegreeWitness.actual_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDegreeWitness.actual_run

/-- info: 'FormalProof4FHE.HasteBoots.WhirDegreeWitness.forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDegreeWitness.forced

/-- info: 'FormalProof4FHE.HasteBoots.WhirDegreeWitness.finishes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDegreeWitness.finishes

/-- info: 'FormalProof4FHE.HasteBoots.WhirDegreeWitness.allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDegreeWitness.allowed

/-- info: 'FormalProof4FHE.HasteBoots.WhirDegreeWitness.legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDegreeWitness.legal

/-- info: 'FormalProof4FHE.HasteBoots.WhirDegreeWitness.only_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDegreeWitness.only_key

/-- info: 'FormalProof4FHE.HasteBoots.WhirDegreeWitness.reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDegreeWitness.reads

/-- info: 'FormalProof4FHE.HasteBoots.WhirDegreeWitness.logged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDegreeWitness.logged

/-- info: 'FormalProof4FHE.HasteBoots.WhirDegreeWitness.actual_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDegreeWitness.actual_keys

/-- info: 'FormalProof4FHE.HasteBoots.WhirDegreeWitness.attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDegreeWitness.attained

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharpDegree.realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharpDegree.realizes

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharpDegree.sufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharpDegree.sufficient

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharpDegree.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharpDegree.restrict

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharpDegree.necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharpDegree.necessary

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharpDegree.exact_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharpDegree.exact_limit

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharpDegree.short_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharpDegree.short_limit

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharpDegree.exact_fee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharpDegree.exact_fee

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharpDegree.optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharpDegree.optimal

/-- info: 'FormalProof4FHE.HasteBoots.WhirSharpDegree.compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSharpDegree.compact

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputIncidence.used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputIncidence.used

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputIncidence.simultaneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputIncidence.simultaneous

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputIncidence.sufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputIncidence.sufficient

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputIncidence.exact_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputIncidence.exact_cap

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputIncidence.exact_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputIncidence.exact_degree

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputIncidence.charge_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputIncidence.charge_floor

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputIncidence.exact_fee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputIncidence.exact_fee

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputIncidence.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputIncidence.finite

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputIncidence.sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputIncidence.sharp

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputIncidence.caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputIncidence.caps

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputIncidence.work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputIncidence.work

/-- info: 'FormalProof4FHE.HasteBoots.WhirInputIncidence.risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirInputIncidence.risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirReadExpectation.increasing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReadExpectation.increasing

/-- info: 'FormalProof4FHE.HasteBoots.WhirReadExpectation.exact_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReadExpectation.exact_reads

/-- info: 'FormalProof4FHE.HasteBoots.WhirReadExpectation.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReadExpectation.bounded

/-- info: 'FormalProof4FHE.HasteBoots.WhirReadExpectation.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirReadExpectation.stable

/-- info: 'FormalProof4FHE.HasteBoots.WhirCaseUnion.prefix_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCaseUnion.prefix_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirCaseUnion.no_increase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCaseUnion.no_increase

/-- info: 'FormalProof4FHE.HasteBoots.WhirCaseUnion.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCaseUnion.covered

/-- info: 'FormalProof4FHE.HasteBoots.WhirCaseUnion.lifetime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCaseUnion.lifetime

/-- info: 'FormalProof4FHE.HasteBoots.WhirCaseUnion.risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCaseUnion.risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirCaseUnion.finite_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCaseUnion.finite_risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirCaseUnion.read_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCaseUnion.read_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirCaseUnion.read_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCaseUnion.read_risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirCertificateEvent.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCertificateEvent.certified

/-- info: 'FormalProof4FHE.HasteBoots.WhirCertificateEvent.wrappers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCertificateEvent.wrappers

/-- info: 'FormalProof4FHE.HasteBoots.WhirCertificateEvent.exact_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCertificateEvent.exact_event

/-- info: 'FormalProof4FHE.HasteBoots.WhirCertificateEvent.exact_lifetime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCertificateEvent.exact_lifetime

/-- info: 'FormalProof4FHE.HasteBoots.WhirCertificateInterval.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCertificateInterval.pair

/-- info: 'FormalProof4FHE.HasteBoots.WhirCertificateInterval.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCertificateInterval.branch

/-- info: 'FormalProof4FHE.HasteBoots.WhirCertificateInterval.failed_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCertificateInterval.failed_mass

/-- info: 'FormalProof4FHE.HasteBoots.WhirCertificateInterval.pending_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCertificateInterval.pending_mass

/-- info: 'FormalProof4FHE.HasteBoots.WhirCertificateInterval.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCertificateInterval.exact

/-- info: 'FormalProof4FHE.HasteBoots.WhirCertificateInterval.interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCertificateInterval.interval

/-- info: 'FormalProof4FHE.HasteBoots.WhirCertificateInterval.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCertificateInterval.budget

/-- info: 'FormalProof4FHE.HasteBoots.WhirCertificateInterval.finite_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCertificateInterval.finite_risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirCertificateInterval.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCertificateInterval.cover

/-- info: 'FormalProof4FHE.HasteBoots.WhirCertificateLimit.measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCertificateLimit.measurable

/-- info: 'FormalProof4FHE.HasteBoots.WhirCertificateLimit.decreasing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCertificateLimit.decreasing

/-- info: 'FormalProof4FHE.HasteBoots.WhirCertificateLimit.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCertificateLimit.gap

/-- info: 'FormalProof4FHE.HasteBoots.WhirCertificateLimit.upper_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCertificateLimit.upper_mass

/-- info: 'FormalProof4FHE.HasteBoots.WhirCertificateLimit.nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCertificateLimit.nested

/-- info: 'FormalProof4FHE.HasteBoots.WhirCertificateLimit.limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCertificateLimit.limit

/-- info: 'FormalProof4FHE.HasteBoots.WhirCertificateLimit.strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCertificateLimit.strict

/-- info: 'FormalProof4FHE.HasteBoots.WhirCertificateLimit.refute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCertificateLimit.refute

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpenPath.resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpenPath.resume

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpenPath.distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpenPath.distinct

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpenPath.decreasing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpenPath.decreasing

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpenPath.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpenPath.cover

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpenPath.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpenPath.stable

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpenPath.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpenPath.exact

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpenPath.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpenPath.finite

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpenPath.finite_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpenPath.finite_exact

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpenPath.charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpenPath.charged

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpenPath.finite_charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpenPath.finite_charged

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpenLogs.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpenLogs.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpenLogs.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpenLogs.same

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpenLogs.cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpenLogs.cells

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpenLogs.measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpenLogs.measurable

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpenLogs.mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpenLogs.mass

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpenLogs.closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpenLogs.closed

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpenLogs.tighter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpenLogs.tighter

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpenLogs.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpenLogs.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpenLogs.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpenLogs.exact

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpenLogs.charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpenLogs.charged

/-- info: 'FormalProof4FHE.HasteBoots.WhirPrefixCharge.prefix_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPrefixCharge.prefix_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirPrefixCharge.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPrefixCharge.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirPrefixCharge.calibrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPrefixCharge.calibrated

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpenLimit.never' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpenLimit.never

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpenLimit.intersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpenLimit.intersection

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpenLimit.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpenLimit.gap

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpenLimit.upper_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpenLimit.upper_mass

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpenLimit.nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpenLimit.nested

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpenLimit.limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpenLimit.limit

/-- info: 'FormalProof4FHE.HasteBoots.WhirOpenLimit.local_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOpenLimit.local_finite

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceSelector.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceSelector.result

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceSelector.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceSelector.selected

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceSelector.pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceSelector.pending

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceSelector.early' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceSelector.early

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceSelector.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceSelector.exact

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceSelector.wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceSelector.wrap

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceSelector.cycle_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceSelector.cycle_exact

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceOverlap.real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceOverlap.real

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceOverlap.lost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceOverlap.lost

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceOverlap.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceOverlap.cover

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceOverlap.risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceOverlap.risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceOverlap.compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceOverlap.compact

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceOverlap.cycle_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceOverlap.cycle_compact

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceBill.decode_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceBill.decode_cycle

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceBill.listed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceBill.listed

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceBill.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceBill.exact

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceBill.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceBill.size

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceBill.risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceBill.risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceBill.compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceBill.compact

/-- info: 'FormalProof4FHE.HasteBoots.WhirPrefixCharge.replay_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPrefixCharge.replay_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceOverlap.compact_bill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceOverlap.compact_bill

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceWindow.amount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceWindow.amount

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceWindow.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceWindow.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceWindow.risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceWindow.risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirNoncePosterior.compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNoncePosterior.compatible

/-- info: 'FormalProof4FHE.HasteBoots.WhirNoncePosterior.winning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNoncePosterior.winning

/-- info: 'FormalProof4FHE.HasteBoots.WhirNoncePosterior.losing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNoncePosterior.losing

/-- info: 'FormalProof4FHE.HasteBoots.WhirNoncePosterior.separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNoncePosterior.separate

/-- info: 'FormalProof4FHE.HasteBoots.WhirNoncePosterior.product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNoncePosterior.product

/-- info: 'FormalProof4FHE.HasteBoots.WhirNoncePosterior.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNoncePosterior.exact

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceSparse.free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceSparse.free

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceSparse.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceSparse.fixed

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceSparse.member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceSparse.member

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceSparse.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceSparse.exact

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceRisk.measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceRisk.measurable

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceRisk.event_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceRisk.event_measurable

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceRisk.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceRisk.branch

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceRisk.prefix_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceRisk.prefix_mass

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceRisk.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceRisk.exact

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceRisk.interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceRisk.interval

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceGrouping.group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceGrouping.group

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceGrouping.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceGrouping.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceGrouping.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceGrouping.transfer

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceGrouping.risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceGrouping.risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceGrouping.cycle_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceGrouping.cycle_risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceBudget.endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceBudget.endpoint

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceBudget.optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceBudget.optimal

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceBudget.no_increase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceBudget.no_increase

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceBudget.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceBudget.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceBudget.risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceBudget.risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceBudget.cycle_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceBudget.cycle_risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceBudget.at_most_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceBudget.at_most_one

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceBudget.charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceBudget.charged

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceBudget.total_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceBudget.total_charge

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceJoin.union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceJoin.union

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceJoin.agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceJoin.agrees

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceJoin.merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceJoin.merge

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceJoin.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceJoin.pair

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceJoin.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceJoin.branch

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceSparse.member_through' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceSparse.member_through

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceSparse.survival_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceSparse.survival_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceSurvival.avoid_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceSurvival.avoid_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceSurvival.product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceSurvival.product

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceSurvival.mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceSurvival.mass

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceSurvival.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceSurvival.exact

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceSurvival.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceSurvival.cover

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveNonce.grind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveNonce.grind

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveNonce.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveNonce.branch

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveNonce.on_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveNonce.on_log

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveNonce.interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveNonce.interval

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveNonce.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveNonce.exact

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveNonce.risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveNonce.risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveNonceBudget.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveNonceBudget.split

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveNonceBudget.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveNonceBudget.bounded

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveNonceBudget.group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveNonceBudget.group

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveNonceBudget.optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveNonceBudget.optimal

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveNonceBudget.priced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveNonceBudget.priced

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveNonceBudget.previous_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveNonceBudget.previous_price

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveNonceBudget.previous_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveNonceBudget.previous_curve

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveNonceBudget.charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveNonceBudget.charged

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveNonceBudget.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveNonceBudget.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirAdaptiveNonceBudget.risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAdaptiveNonceBudget.risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeededNonce.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeededNonce.uniform

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeededNonce.short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeededNonce.short

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeededNonce.calibrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeededNonce.calibrated

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeededNonce.prepared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeededNonce.prepared

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeededNonce.event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeededNonce.event

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeededNonce.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeededNonce.exact

/-- info: 'FormalProof4FHE.HasteBoots.WhirSeededNonce.risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirSeededNonce.risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirMinedCase.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMinedCase.same

/-- info: 'FormalProof4FHE.HasteBoots.WhirMinedCase.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMinedCase.returned

/-- info: 'FormalProof4FHE.HasteBoots.WhirMinedCase.subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMinedCase.subset

/-- info: 'FormalProof4FHE.HasteBoots.WhirMinedCase.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMinedCase.full

/-- info: 'FormalProof4FHE.HasteBoots.WhirMinedCase.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMinedCase.exact

/-- info: 'FormalProof4FHE.HasteBoots.WhirMinedCase.risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMinedCase.risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirMinedCase.prefix_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMinedCase.prefix_exact

/-- info: 'FormalProof4FHE.HasteBoots.WhirMinedCase.prefix_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMinedCase.prefix_risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundChain.machine_priced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundChain.machine_priced

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundChain.accepted_priced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundChain.accepted_priced

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalExtraction.scaled_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalExtraction.scaled_le

/-- info: 'FormalProof4FHE.HasteBoots.WhirCausalExtraction.priced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCausalExtraction.priced

/-- info: 'FormalProof4FHE.HasteBoots.WhirCommandPrice.rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCommandPrice.rate

/-- info: 'FormalProof4FHE.HasteBoots.WhirCommandPrice.extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCommandPrice.extraction

/-- info: 'FormalProof4FHE.HasteBoots.WhirCommandPrice.ledger_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCommandPrice.ledger_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirCommandPrice.stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCommandPrice.stages

/-- info: 'FormalProof4FHE.HasteBoots.WhirScaledPrice.tiny' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScaledPrice.tiny

/-- info: 'FormalProof4FHE.HasteBoots.WhirScaledPrice.probes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScaledPrice.probes

/-- info: 'FormalProof4FHE.HasteBoots.WhirScaledPrice.price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScaledPrice.price

/-- info: 'FormalProof4FHE.HasteBoots.WhirScaledSelection.old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScaledSelection.old

/-- info: 'FormalProof4FHE.HasteBoots.WhirScaledSelection.scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScaledSelection.scaled

/-- info: 'FormalProof4FHE.HasteBoots.WhirScaledSelection.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScaledSelection.one

/-- info: 'FormalProof4FHE.HasteBoots.WhirScaledSelection.previous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScaledSelection.previous

/-- info: 'FormalProof4FHE.HasteBoots.WhirScaledSelection.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScaledSelection.total

/-- info: 'FormalProof4FHE.HasteBoots.WhirScaledSelection.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScaledSelection.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirScaledSelection.adaptive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScaledSelection.adaptive

/-- info: 'FormalProof4FHE.HasteBoots.WhirScaledPool.criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScaledPool.criterion

/-- info: 'FormalProof4FHE.HasteBoots.WhirScaledPool.counts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScaledPool.counts

/-- info: 'FormalProof4FHE.HasteBoots.WhirScaledPool.each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScaledPool.each

/-- info: 'FormalProof4FHE.HasteBoots.WhirScaledPool.pooled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScaledPool.pooled

/-- info: 'FormalProof4FHE.HasteBoots.WhirScaledPool.combined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScaledPool.combined

/-- info: 'FormalProof4FHE.HasteBoots.WhirScaledPool.family_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScaledPool.family_cost

/-- info: 'FormalProof4FHE.HasteBoots.WhirScaledPool.family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScaledPool.family

/-- info: 'FormalProof4FHE.HasteBoots.WhirScaledMiner.risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScaledMiner.risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirScaledMiner.split_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScaledMiner.split_window

/-- info: 'FormalProof4FHE.HasteBoots.WhirScaledMiner.early_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScaledMiner.early_risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirScaledMiner.counts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScaledMiner.counts

/-- info: 'FormalProof4FHE.HasteBoots.WhirScaledMiner.routed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirScaledMiner.routed

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceInflation.normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceInflation.normalized

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceInflation.capped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceInflation.capped

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceInflation.weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceInflation.weighted

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceInflation.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceInflation.uniform

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceReuse.local_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceReuse.local_mass

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceReuse.invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceReuse.invariant

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceReuse.of_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceReuse.of_branch

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceReuse.inflation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceReuse.inflation

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceReuse.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceReuse.budget

/-- info: 'FormalProof4FHE.HasteBoots.WhirMinerReuse.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMinerReuse.fits

/-- info: 'FormalProof4FHE.HasteBoots.WhirMinerReuse.allows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMinerReuse.allows

/-- info: 'FormalProof4FHE.HasteBoots.WhirMinerReuse.one_byte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMinerReuse.one_byte

/-- info: 'FormalProof4FHE.HasteBoots.WhirMinerReuse.two_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMinerReuse.two_bytes

/-- info: 'FormalProof4FHE.HasteBoots.WhirMinerReuse.three_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMinerReuse.three_bytes

/-- info: 'FormalProof4FHE.HasteBoots.WhirMinerReuse.prefix_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMinerReuse.prefix_risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirMinerReuse.lifetime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMinerReuse.lifetime

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceDiscount.subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceDiscount.subset

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceDiscount.factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceDiscount.factor

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceDiscount.invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceDiscount.invariant

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceDiscount.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceDiscount.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceDiscount.union_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceDiscount.union_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceDiscount.half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceDiscount.half

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceDiscount.counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceDiscount.counted

/-- info: 'FormalProof4FHE.HasteBoots.WhirWinnerCost.subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWinnerCost.subset

/-- info: 'FormalProof4FHE.HasteBoots.WhirWinnerCost.passing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWinnerCost.passing

/-- info: 'FormalProof4FHE.HasteBoots.WhirWinnerCost.factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWinnerCost.factor

/-- info: 'FormalProof4FHE.HasteBoots.WhirWinnerCost.invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWinnerCost.invariant

/-- info: 'FormalProof4FHE.HasteBoots.WhirWinnerCost.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirWinnerCost.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirDiscountMiner.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDiscountMiner.fits

/-- info: 'FormalProof4FHE.HasteBoots.WhirDiscountMiner.counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDiscountMiner.counted

/-- info: 'FormalProof4FHE.HasteBoots.WhirDiscountMiner.full_winner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDiscountMiner.full_winner

/-- info: 'FormalProof4FHE.HasteBoots.WhirDiscountMiner.enough' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDiscountMiner.enough

/-- info: 'FormalProof4FHE.HasteBoots.WhirDiscountMiner.rates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDiscountMiner.rates

/-- info: 'FormalProof4FHE.HasteBoots.WhirDiscountMiner.winning_rates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDiscountMiner.winning_rates

/-- info: 'FormalProof4FHE.HasteBoots.WhirDiscountMiner.inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDiscountMiner.inputs

/-- info: 'FormalProof4FHE.HasteBoots.WhirDiscountMiner.check_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDiscountMiner.check_inputs

/-- info: 'FormalProof4FHE.HasteBoots.WhirDiscountMiner.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDiscountMiner.budget

/-- info: 'FormalProof4FHE.HasteBoots.WhirDiscountMiner.prefix_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDiscountMiner.prefix_risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirDiscountMiner.lifetime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirDiscountMiner.lifetime

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceEnvelope.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceEnvelope.length

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceEnvelope.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceEnvelope.count

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceEnvelope.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceEnvelope.point

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceEnvelope.geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceEnvelope.geometric

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceEnvelope.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceEnvelope.total

/-- info: 'FormalProof4FHE.HasteBoots.WhirNonceEnvelope.term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirNonceEnvelope.term

/-- info: 'FormalProof4FHE.HasteBoots.WhirIndexPool.index_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirIndexPool.index_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirIndexPool.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirIndexPool.uniform

/-- info: 'FormalProof4FHE.HasteBoots.WhirIndexPool.risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirIndexPool.risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirIndexMiner.preparation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirIndexMiner.preparation

/-- info: 'FormalProof4FHE.HasteBoots.WhirIndexMiner.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirIndexMiner.length

/-- info: 'FormalProof4FHE.HasteBoots.WhirIndexMiner.counts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirIndexMiner.counts

/-- info: 'FormalProof4FHE.HasteBoots.WhirIndexMiner.family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirIndexMiner.family

/-- info: 'FormalProof4FHE.HasteBoots.WhirIndexMiner.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirIndexMiner.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirVerifierKeys.mapped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVerifierKeys.mapped

/-- info: 'FormalProof4FHE.HasteBoots.WhirVerifierKeys.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVerifierKeys.append

/-- info: 'FormalProof4FHE.HasteBoots.WhirVerifierKeys.fetch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVerifierKeys.fetch

/-- info: 'FormalProof4FHE.HasteBoots.WhirVerifierKeys.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVerifierKeys.same

/-- info: 'FormalProof4FHE.HasteBoots.WhirVerifierKeys.distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirVerifierKeys.distinct

/-- info: 'FormalProof4FHE.HasteBoots.WhirAcceptTransfer.project' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAcceptTransfer.project

/-- info: 'FormalProof4FHE.HasteBoots.WhirAcceptTransfer.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAcceptTransfer.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirAcceptTransfer.injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAcceptTransfer.injective

/-- info: 'FormalProof4FHE.HasteBoots.WhirAcceptTransfer.sep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAcceptTransfer.sep

/-- info: 'FormalProof4FHE.HasteBoots.WhirAcceptTransfer.mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAcceptTransfer.mass

/-- info: 'FormalProof4FHE.HasteBoots.WhirAcceptTransfer.stream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAcceptTransfer.stream

/-- info: 'FormalProof4FHE.HasteBoots.WhirAcceptTransfer.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAcceptTransfer.transfer

/-- info: 'FormalProof4FHE.HasteBoots.WhirAcceptTransfer.bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAcceptTransfer.bytes

/-- info: 'FormalProof4FHE.HasteBoots.WhirAcceptTransfer.dominated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirAcceptTransfer.dominated

/-- info: 'FormalProof4FHE.HasteBoots.WhirMinerAudit.flag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMinerAudit.flag

/-- info: 'FormalProof4FHE.HasteBoots.WhirMinerAudit.final_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMinerAudit.final_event

/-- info: 'FormalProof4FHE.HasteBoots.WhirMinerAudit.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMinerAudit.selected

/-- info: 'FormalProof4FHE.HasteBoots.WhirMinerAudit.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMinerAudit.exact

/-- info: 'FormalProof4FHE.HasteBoots.WhirMinerAudit.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMinerAudit.full

/-- info: 'FormalProof4FHE.HasteBoots.WhirMinerAudit.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMinerAudit.covers

/-- info: 'FormalProof4FHE.HasteBoots.WhirMinerAudit.mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMinerAudit.mass

/-- info: 'FormalProof4FHE.HasteBoots.WhirMinerAudit.prefix_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMinerAudit.prefix_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirMinerAudit.lifetime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMinerAudit.lifetime

/-- info: 'FormalProof4FHE.HasteBoots.WhirPathFactor.chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPathFactor.chain

/-- info: 'FormalProof4FHE.HasteBoots.WhirPathFactor.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPathFactor.exact

/-- info: 'FormalProof4FHE.HasteBoots.WhirPathFactor.heavy_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPathFactor.heavy_mass

/-- info: 'FormalProof4FHE.HasteBoots.WhirPathFactor.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPathFactor.transfer

/-- info: 'FormalProof4FHE.HasteBoots.WhirPathFactor.ideal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPathFactor.ideal

/-- info: 'FormalProof4FHE.HasteBoots.WhirPathFactor.empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPathFactor.empty

/-- info: 'FormalProof4FHE.HasteBoots.WhirStatement.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStatement.accepted

/-- info: 'FormalProof4FHE.HasteBoots.WhirStatement.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStatement.sound

/-- info: 'FormalProof4FHE.HasteBoots.WhirStatement.subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStatement.subset

/-- info: 'FormalProof4FHE.HasteBoots.WhirStatement.risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStatement.risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirStatement.calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStatement.calls

/-- info: 'FormalProof4FHE.HasteBoots.WhirStatementMiner.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStatementMiner.checked

/-- info: 'FormalProof4FHE.HasteBoots.WhirStatementMiner.final_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStatementMiner.final_event

/-- info: 'FormalProof4FHE.HasteBoots.WhirStatementMiner.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStatementMiner.exact

/-- info: 'FormalProof4FHE.HasteBoots.WhirStatementMiner.subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStatementMiner.subset

/-- info: 'FormalProof4FHE.HasteBoots.WhirStatementMiner.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStatementMiner.covers

/-- info: 'FormalProof4FHE.HasteBoots.WhirStatementMiner.ideal_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStatementMiner.ideal_bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirStatementMiner.compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStatementMiner.compare

/-- info: 'FormalProof4FHE.HasteBoots.WhirStatementMiner.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStatementMiner.fixed

/-- info: 'FormalProof4FHE.HasteBoots.WhirStatementMiner.lifetime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStatementMiner.lifetime

/-- info: 'FormalProof4FHE.HasteBoots.WhirStatementMiner.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStatementMiner.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirStatementMiner.machine_ideal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirStatementMiner.machine_ideal

/-- info: 'FormalProof4FHE.HasteBoots.WhirRadixRows.read_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRadixRows.read_sub

/-- info: 'FormalProof4FHE.HasteBoots.WhirRadixRows.equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRadixRows.equal

/-- info: 'FormalProof4FHE.HasteBoots.WhirRadixRows.product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRadixRows.product

/-- info: 'FormalProof4FHE.HasteBoots.WhirRadixRows.bit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRadixRows.bit

/-- info: 'FormalProof4FHE.HasteBoots.WhirRadixRows.packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRadixRows.packed

/-- info: 'FormalProof4FHE.HasteBoots.WhirRadixRows.range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRadixRows.range

/-- info: 'FormalProof4FHE.HasteBoots.WhirRadixRows.read_digit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRadixRows.read_digit

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsRows.read_convolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsRows.read_convolution

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsRows.read_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsRows.read_increment

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsRows.switched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsRows.switched

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsRotation.read_rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsRotation.read_rotation

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsRotation.read_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsRotation.read_step

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsRotation.chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsRotation.chain

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsRotation.read_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsRotation.read_initial

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsRotation.read_bias' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsRotation.read_bias

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsRelation.schedule_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsRelation.schedule_run

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsRelation.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsRelation.correct

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsRelation.output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsRelation.output

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsRelation.relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsRelation.relation

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsRelation.subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsRelation.subset

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsRelation.risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsRelation.risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsRelation.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsRelation.covers

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsRelation.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsRelation.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsRelation.machine_ideal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsRelation.machine_ideal

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsEmit.installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsEmit.installed

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsEmit.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsEmit.split

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsEmit.atIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsEmit.atIndex

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsEmit.equality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsEmit.equality

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsEmit.boolean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsEmit.boolean

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsEmit.linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsEmit.linked

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsEmit.hidden_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsEmit.hidden_size

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsCompiler.each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsCompiler.each

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsCompiler.chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsCompiler.chain

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsCompiler.switched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsCompiler.switched

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsCompiler.registered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsCompiler.registered

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsCompiler.constructed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsCompiler.constructed

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsPlacement.row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsPlacement.row

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsPlacement.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsPlacement.mul

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsPlacement.at_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsPlacement.at_position

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsPlacement.present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsPlacement.present

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsPlacement.registered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsPlacement.registered

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsPlacement.package_registered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsPlacement.package_registered

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsCase.registered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsCase.registered

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsCase.output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsCase.output

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsCase.subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsCase.subset

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsCase.risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsCase.risk

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsCase.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsCase.machine

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsCase.machine_ideal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsCase.machine_ideal

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsWord.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsWord.correct

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsWord.unmasked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsWord.unmasked

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsWord.small' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsWord.small

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsWord.reconstruct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsWord.reconstruct

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsWord.guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsWord.guard

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsWord.read_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsWord.read_slice

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsWord.read_digit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsWord.read_digit

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsWord.combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsWord.combine

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsWord.allRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsWord.allRows

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsWord.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsWord.same

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsWord.bit_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsWord.bit_zero

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsWord.satisfied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsWord.satisfied

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsWitness.reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsWitness.reads

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsWitness.diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsWitness.diff

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsWitness.inc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsWitness.inc

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsWitness.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsWitness.next

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsWitness.sides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsWitness.sides

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsWitness.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsWitness.last

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsHonest.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsHonest.path

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsHonest.solved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsHonest.solved

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsHonest.witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsHonest.witness

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsAssignment.installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsAssignment.installed

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsAssignment.at_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsAssignment.at_index

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsAssignment.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsAssignment.zero

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsAssignment.valid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsAssignment.valid_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsAssignment.constructed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsAssignment.constructed

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateFrame.coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateFrame.coordinate

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateFrame.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateFrame.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateFrame.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateFrame.unique

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsFrame.gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsFrame.gate

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsFrame.row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsFrame.row

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsTransfer.retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsTransfer.retained

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsTransfer.untouched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsTransfer.untouched

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsTransfer.preserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsTransfer.preserved

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsTransfer.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsTransfer.extend

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsTransfer.compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsTransfer.compiled

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsTransfer.separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsTransfer.separated

/-- info: 'FormalProof4FHE.HasteBoots.WhirPbsTransfer.equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirPbsTransfer.equivalent

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateHonest.padded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateHonest.padded

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateHonest.absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateHonest.absent

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateHonest.vanishes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateHonest.vanishes

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateHonest.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateHonest.start

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateHonest.terminal_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateHonest.terminal_ok

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateMessages.represent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateMessages.represent

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateMessages.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateMessages.read

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateMessages.degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateMessages.degree

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateMessages.causal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateMessages.causal

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateMessages.eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateMessages.eval

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateMessages.before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateMessages.before

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateMessages.after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateMessages.after

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateMessages.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateMessages.finish

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateMessages.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateMessages.start

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateBalance.read_blind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateBalance.read_blind

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateBalance.read_gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateBalance.read_gate

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateBalance.gates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateBalance.gates

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateBalance.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateBalance.same

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateBalance.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateBalance.valid

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateBalance.coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateBalance.coefficients

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateBalance.aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateBalance.aux

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBatch.unpack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBatch.unpack

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBatch.prior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBatch.prior

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBatch.polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBatch.polynomial

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBatch.claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBatch.claims

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBatch.checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBatch.checks

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBatch.consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBatch.consistent

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBatch.linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBatch.linear

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBatch.scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBatch.scale

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestMatrix.claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestMatrix.claims

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestMatrix.matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestMatrix.matrix

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestMatrix.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestMatrix.exact

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestMatrix.opened_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestMatrix.opened_all

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestWire.diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestWire.diagonal

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestWire.linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestWire.linked

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestWire.opened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestWire.opened

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStatement.statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStatement.statement

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStatement.compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStatement.compiled

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLoop.pure_run' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLoop.pure_run

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLoop.join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLoop.join

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLoop.parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLoop.parts

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLoop.done' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLoop.done

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLoop.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLoop.tail

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLoop.shifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLoop.shifted

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLoop.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLoop.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGate.causal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGate.causal

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGate.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGate.valid

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGate.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGate.accepted

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGate.consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGate.consistent

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateFailure.profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateFailure.profile

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateFailure.exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateFailure.exhausted

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateFailure.failed_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateFailure.failed_next

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateFailure.stalled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateFailure.stalled

/-- info: 'FormalProof4FHE.HasteBoots.WhirGateFailure.reason' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirGateFailure.reason

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestFork.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestFork.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestFork.opened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestFork.opened

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPrepare.success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPrepare.success

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPrepare.ensure_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPrepare.ensure_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPrepare.every' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPrepare.every

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPrepare.matches_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPrepare.matches_root

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPrepare.full' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPrepare.full

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPrepare.prepared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPrepare.prepared

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPrefix.follow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPrefix.follow

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPrefix.nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPrefix.nested

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPrefix.guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPrefix.guarded

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPrefix.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPrefix.returned

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPrefix.final_draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPrefix.final_draw

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPrefix.begin_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPrefix.begin_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPrefix.ready_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPrefix.ready_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPrefix.trace' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPrefix.trace

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPrefix.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPrefix.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCompiled.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCompiled.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCompiled.execute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCompiled.execute

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCompiled.compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCompiled.compiled

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSiblings.singleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSiblings.singleton

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSiblings.consume' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSiblings.consume

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSiblings.source' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSiblings.source

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSiblings.sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSiblings.sorted

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSiblings.smaller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSiblings.smaller

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSiblings.last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSiblings.last

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestTree.hashed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestTree.hashed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestTree.level_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestTree.level_ok

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestTree.tree_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestTree.tree_ok

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestTree.leaves_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestTree.leaves_ok

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestTree.zipped' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestTree.zipped

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestTree.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestTree.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestQueries.positions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestQueries.positions

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestQueries.drawn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestQueries.drawn

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestQueries.exchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestQueries.exchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestQueries.lookup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestQueries.lookup

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestQueries.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestQueries.accepted

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBase.count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBase.count

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBase.read_group' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBase.read_group

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBase.read_mask' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBase.read_mask

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBase.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBase.accepted

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRound.sampled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRound.sampled

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRound.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRound.complete

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRound.extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRound.extension

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRound.bindings' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRound.bindings

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRound.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRound.first

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDraw.bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDraw.bind

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDraw.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDraw.read

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDraw.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDraw.evaluate

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDraw.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDraw.accepted

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDraw.failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDraw.failed

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundFailure.rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundFailure.rejected

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundFailure.ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundFailure.ready

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundFailure.necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundFailure.necessary

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundFailure.extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundFailure.extension

/-- info: 'FormalProof4FHE.HasteBoots.WhirRoundFailure.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirRoundFailure.first

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestFinal.shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestFinal.shape

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestFinal.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestFinal.read

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestFinal.comparisons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestFinal.comparisons

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestFinal.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestFinal.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirFinalCode.cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFinalCode.cell

/-- info: 'FormalProof4FHE.HasteBoots.WhirFinalCode.coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFinalCode.coefficient

/-- info: 'FormalProof4FHE.HasteBoots.WhirFinalCode.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFinalCode.agreement

/-- info: 'FormalProof4FHE.HasteBoots.WhirFinalCode.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFinalCode.accepted

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestExecute.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestExecute.decoded

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestExecute.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestExecute.correct

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestExecute.failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestExecute.failure

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestExecute.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestExecute.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestExecute.rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestExecute.rows

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestExecute.exists_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestExecute.exists_replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestWeights.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestWeights.step

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestWeights.rebuilt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestWeights.rebuilt

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestWeights.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestWeights.length

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestWeights.shifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestWeights.shifted

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestWeights.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestWeights.size

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestTerminal.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestTerminal.terminal

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestTerminal.continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestTerminal.continuation

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestShift.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestShift.correct

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestShift.queried' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestShift.queried

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestShift.state_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestShift.state_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestShift.shifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestShift.shifted

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestShift.cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestShift.cell

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestShift.extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestShift.extension

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestShift.carry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestShift.carry

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSource.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSource.fixed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSource.base_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSource.base_fixed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSource.at_index' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSource.at_index

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSource.cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSource.cell

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSource.masked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSource.masked

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestInitial.row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestInitial.row

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestInitial.linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestInitial.linear

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestInitial.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestInitial.initial

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestResponse.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestResponse.full

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestResponse.sampled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestResponse.sampled

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestFirst.carry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestFirst.carry

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStage.ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStage.ready

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStage.failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStage.failed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestChain.size1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestChain.size1

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestChain.size2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestChain.size2

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestReplay.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestReplay.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestReplay.generated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestReplay.generated

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestInstall.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestInstall.count

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestInstall.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestInstall.same

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestInstall.installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestInstall.installed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestFailure.rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestFailure.rejected

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestMasked.counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestMasked.counted

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestMasked.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestMasked.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestProver.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestProver.accepted

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCompletion.ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCompletion.ready

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCompletion.available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCompletion.available

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCompletion.compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCompletion.compiled

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSlots.added' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSlots.added

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSlots.known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSlots.known

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSlots.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSlots.source

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSlots.insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSlots.insert

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSlots.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSlots.accepted

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSlots.necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSlots.necessary

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLayout.singles' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLayout.singles

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLayout.zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLayout.zero

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLayout.key_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLayout.key_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLayout.member' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLayout.member

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLayout.agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLayout.agree

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLayout.filled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLayout.filled

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLayout.one_group' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLayout.one_group

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLayout.joint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLayout.joint

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGroups.congruent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGroups.congruent

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGroups.committed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGroups.committed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGroups.attached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGroups.attached

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGroups.roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGroups.roots

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGroups.prepared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGroups.prepared

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestTemplate.gates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestTemplate.gates

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestTemplate.balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestTemplate.balance

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestTemplate.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestTemplate.same

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestParent.early' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestParent.early

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestParent.block_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestParent.block_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestParent.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestParent.first

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestParent.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestParent.selected

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestParent.actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestParent.actual

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestParent.separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestParent.separate

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestParent.ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestParent.ready

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestParent.committed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestParent.committed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDraws.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDraws.split

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDraws.available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDraws.available

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestHeader.exact_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestHeader.exact_run

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestHeader.compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestHeader.compiled

/-- info: 'FormalProof4FHE.HasteBoots.WhirFixedAssignment.grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFixedAssignment.grouped

/-- info: 'FormalProof4FHE.HasteBoots.WhirFixedAssignment.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFixedAssignment.single

/-- info: 'FormalProof4FHE.HasteBoots.WhirFixedAssignment.one_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirFixedAssignment.one_group

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestMultiplicity.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestMultiplicity.read

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestMultiplicity.untouched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestMultiplicity.untouched

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestMultiplicity.cancelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestMultiplicity.cancelled

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestMultiplicity.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestMultiplicity.same

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestMultiplicity.separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestMultiplicity.separated

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestMultiplicity.measured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestMultiplicity.measured

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestMultiplicity.lookups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestMultiplicity.lookups

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRegistered.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRegistered.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRegistered.grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRegistered.grouped

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRegistered.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRegistered.single

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRepetitions.assigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRepetitions.assigned

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRepetitions.width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRepetitions.width

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRepetitions.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRepetitions.unique

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRepetitions.contribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRepetitions.contribution

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRepetitions.regroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRepetitions.regroup

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestColumns.tuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestColumns.tuple

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestColumns.evaluated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestColumns.evaluated

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestColumns.lifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestColumns.lifted

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestColumns.denominator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestColumns.denominator

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCounts.cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCounts.cell

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCounts.weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCounts.weighted

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLookup.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLookup.fits

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLookup.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLookup.read

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLookup.ratios' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLookup.ratios

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLookup.counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLookup.counted

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLookup.grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLookup.grouped

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestFractions.checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestFractions.checks

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestFractions.compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestFractions.compiled

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEntries.member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEntries.member

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEntries.generated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEntries.generated

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEntries.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEntries.root

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEntries.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEntries.branch

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEntries.checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEntries.checks

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestHistograms.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestHistograms.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestHistograms.grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestHistograms.grouped

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestHistograms.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestHistograms.single

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDeep.at_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDeep.at_point

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDeep.interpolate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDeep.interpolate

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDeep.criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDeep.criterion

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDeep.computed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDeep.computed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestTransforms.blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestTransforms.blocks

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestTransforms.plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestTransforms.plain

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestTransforms.transformed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestTransforms.transformed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestTransforms.ntt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestTransforms.ntt

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestTransforms.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestTransforms.correct

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLanes.compressed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLanes.compressed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLanes.present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLanes.present

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLanes.routed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLanes.routed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPayload.distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPayload.distinct

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPayload.filled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPayload.filled

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPayload.claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPayload.claims

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageFrames.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageFrames.decoded

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageFrames.claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageFrames.claims

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageFrames.sampled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageFrames.sampled

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPointers.loaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPointers.loaded

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPointers.renamed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPointers.renamed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPointers.agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPointers.agrees

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPointers.matchesInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPointers.matchesInput

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPointers.computed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPointers.computed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageInputs.claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageInputs.claims

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageInputs.attach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageInputs.attach

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageInputs.generated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageInputs.generated

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageInputs.compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageInputs.compatible

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageInputs.fromSampled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageInputs.fromSampled

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageInputs.issued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageInputs.issued

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBranches.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBranches.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBranches.grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBranches.grouped

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBranches.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBranches.single

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGateBounds.plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGateBounds.plus

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGateBounds.times' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGateBounds.times

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGateBounds.sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGateBounds.sum

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGateBounds.product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGateBounds.product

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGateBounds.top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGateBounds.top

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGateBounds.mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGateBounds.mask

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGateBounds.layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGateBounds.layer

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGateBounds.patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGateBounds.patch

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLinearRows.projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLinearRows.projection

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLinearRows.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLinearRows.source

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLinearRows.shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLinearRows.shared

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLinearRows.column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLinearRows.column

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLinearRows.fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLinearRows.fold

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLinearRows.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLinearRows.terminal

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLinearRows.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLinearRows.lift

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLinearRows.mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLinearRows.mask

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPrefixRows.write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPrefixRows.write

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPrefixRows.gkr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPrefixRows.gkr

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPrefixRows.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPrefixRows.terminal

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPrefixRows.lifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPrefixRows.lifted

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPrefixRows.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPrefixRows.covered

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSeparation.inherited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSeparation.inherited

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSeparation.conflict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSeparation.conflict

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSeparation.separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSeparation.separated

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSeparation.prefixRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSeparation.prefixRows

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSeparation.linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSeparation.linear

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSeparation.reserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSeparation.reserved

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSeparation.blank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSeparation.blank

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrRows.fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrRows.fraction

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrRows.top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrRows.top

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrRows.layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrRows.layer

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrRows.rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrRows.rows

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestTerminalRows.shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestTerminalRows.shared

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestTerminalRows.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestTerminalRows.terminal

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestTerminalRows.lifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestTerminalRows.lifted

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestTerminalRows.mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestTerminalRows.mask

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBaseRows.write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBaseRows.write

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBaseRows.multiplicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBaseRows.multiplicity

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBaseRows.gkr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBaseRows.gkr

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBaseRows.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBaseRows.terminal

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBaseRows.lifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBaseRows.lifted

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBaseRows.masks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBaseRows.masks

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBaseRows.assembledValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBaseRows.assembledValid

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBaseCircuit.linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBaseCircuit.linear

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBaseCircuit.blank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBaseCircuit.blank

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBaseCircuit.base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBaseCircuit.base

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBaseCircuit.separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBaseCircuit.separated

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBaseCircuit.compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBaseCircuit.compiled

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPhysical.direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPhysical.direct

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPhysical.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPhysical.lower

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPhysical.opened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPhysical.opened

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPhysical.foldedRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPhysical.foldedRows

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPhysical.sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPhysical.sources

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPhysical.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPhysical.terminal

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLayerMessages.causal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLayerMessages.causal

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLayerMessages.eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLayerMessages.eval

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLayerMessages.before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLayerMessages.before

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLayerMessages.after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLayerMessages.after

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLayerMessages.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLayerMessages.finish

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLayerMessages.degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLayerMessages.degree

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLayerMessages.state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLayerMessages.state

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLayerMessages.checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLayerMessages.checks

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLevels.childValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLevels.childValues

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLevels.previous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLevels.previous

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLevels.endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLevels.endpoints

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLevels.levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLevels.levels

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLevels.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLevels.trace

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestFractionWords.rootNonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestFractionWords.rootNonzero

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestFractionWords.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestFractionWords.read

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageArithmetic.issued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageArithmetic.issued

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageArithmetic.folds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageArithmetic.folds

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageArithmetic.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageArithmetic.root

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageArithmetic.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageArithmetic.terminal

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageArithmetic.checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageArithmetic.checks

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageArithmetic.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageArithmetic.trace

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestArithmetic.arithmetic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestArithmetic.arithmetic

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestArithmetic.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestArithmetic.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestArithmetic.grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestArithmetic.grouped

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestArithmetic.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestArithmetic.single

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRetries.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRetries.accepted

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRetries.allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRetries.allowed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRetries.zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRetries.zeros

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRetries.padded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRetries.padded

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRetries.cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRetries.cell

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRetries.active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRetries.active

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRetries.nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRetries.nonzero

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPadding.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPadding.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPadding.empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPadding.empty

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPadding.automatic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPadding.automatic

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPadding.criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPadding.criterion

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRetryProver.sampled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRetryProver.sampled

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRetryProver.nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRetryProver.nonzero

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRetryProver.messages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRetryProver.messages

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRetryProver.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRetryProver.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRetryProver.grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRetryProver.grouped

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRetryProver.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRetryProver.single

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageSampler.exact_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageSampler.exact_run

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageSampler.passed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageSampler.passed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageSampler.mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageSampler.mask

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageFailure.stalled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageFailure.stalled

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageFailure.failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageFailure.failed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageFailure.success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageFailure.success

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageReplay.recovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageReplay.recovered

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageReplay.truthful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageReplay.truthful

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageReplay.draws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageReplay.draws

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageReplay.localDraws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageReplay.localDraws

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageReplay.adapted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageReplay.adapted

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageReplay.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageReplay.recorded

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageRun.framing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageRun.framing

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageRun.draws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageRun.draws

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageRun.frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageRun.frames

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageRun.mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageRun.mask

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageRun.residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageRun.residual

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageRun.written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageRun.written

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGenerated.safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGenerated.safe

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGenerated.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGenerated.pair

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGenerated.messages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGenerated.messages

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGenerated.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGenerated.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGenerated.grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGenerated.grouped

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGenerated.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGenerated.single

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRoutes.lanes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRoutes.lanes

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRoutes.gaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRoutes.gaps

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRoutes.consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRoutes.consistent

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStagePair.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStagePair.split

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStagePair.succeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStagePair.succeeds

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStagePair.truthful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStagePair.truthful

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStagePair.emitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStagePair.emitted

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPrelude.retries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPrelude.retries

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPrelude.transcript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPrelude.transcript

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCodeword.nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCodeword.nonzero

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCodeword.distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCodeword.distinct

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCodeword.degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCodeword.degree

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCodeword.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCodeword.evaluate

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCodeword.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCodeword.fits

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCodeword.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCodeword.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCodeword.exact_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCodeword.exact_word

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSampledDeep.computed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSampledDeep.computed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSampledDeep.at_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSampledDeep.at_node

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSampledDeep.compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSampledDeep.compatible

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSampledDeep.encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSampledDeep.encoded

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSampledDeep.independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSampledDeep.independent

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSampledDeep.criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSampledDeep.criterion

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSampledDeep.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSampledDeep.full

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDeepFields.linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDeepFields.linear

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDeepFields.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDeepFields.bounded

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDeepFields.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDeepFields.regular

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDeepFields.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDeepFields.realize

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDeepFields.necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDeepFields.necessary

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDeepFields.exact_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDeepFields.exact_fields

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDeepFields.from_symbols' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDeepFields.from_symbols

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDeepFields.conflict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDeepFields.conflict

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestResolved.attach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestResolved.attach

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestResolved.written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestResolved.written

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestResolved.exact_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestResolved.exact_branch

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestResolved.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestResolved.regular

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestResolved.bound_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestResolved.bound_word

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLogs.truthful' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLogs.truthful

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLogs.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLogs.trace

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLogs.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLogs.transfer

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLogs.local_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLogs.local_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLogs.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLogs.extend

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCombined.observed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCombined.observed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCombined.stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCombined.stage

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCombined.combined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCombined.combined

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCombined.agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCombined.agrees

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCombined.prelude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCombined.prelude

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCombined.fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCombined.fields

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCompiledFields.automatic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCompiledFields.automatic

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCompiledFields.executed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCompiledFields.executed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCompiledFields.transcript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCompiledFields.transcript

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCompiledFields.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCompiledFields.pair

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCompiledFields.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCompiledFields.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCompiledFields.grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCompiledFields.grouped

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCompiledFields.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCompiledFields.single

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBank.shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBank.shared

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBank.opened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBank.opened

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBank.folded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBank.folded

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBank.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBank.correct

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBank.installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBank.installed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBank.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBank.stable

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestChainWriter.fractions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestChainWriter.fractions

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestChainWriter.coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestChainWriter.coordinates

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestChainWriter.polys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestChainWriter.polys

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestChainWriter.levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestChainWriter.levels

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestChainWriter.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestChainWriter.stable

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRebind.payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRebind.payload

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRebind.description' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRebind.description

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRebind.routed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRebind.routed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRebind.bank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRebind.bank

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBranchWriter.emitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBranchWriter.emitted

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBranchWriter.generated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBranchWriter.generated

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBranchWriter.replayed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBranchWriter.replayed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBranchWriter.sampled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBranchWriter.sampled

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRegisteredPlan.routed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRegisteredPlan.routed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRegisteredPlan.local_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRegisteredPlan.local_stage

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPackageWriter.wires' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPackageWriter.wires

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPackageWriter.claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPackageWriter.claims

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPackageWriter.payloads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPackageWriter.payloads

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPackageSampler.exact_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPackageSampler.exact_run

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPackageSampler.success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPackageSampler.success

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPackageSampler.truthful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPackageSampler.truthful

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPackageSampler.claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPackageSampler.claims

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPackageFields.fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPackageFields.fields

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPackageFields.stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPackageFields.stages

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPackageFields.exact_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPackageFields.exact_log

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRootFamily.section_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRootFamily.section_root

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRootFamily.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRootFamily.same

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRootFamily.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRootFamily.fixed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRootFamily.installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRootFamily.installed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRootFamily.required' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRootFamily.required

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRootFamily.criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRootFamily.criterion

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRootFamily.sampled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRootFamily.sampled

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRootFamily.by_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRootFamily.by_root

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPackageRun.exact_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPackageRun.exact_run

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPackageRun.data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPackageRun.data

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPackageRun.history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPackageRun.history

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPackageRun.payload_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPackageRun.payload_runs

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPackageRun.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPackageRun.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPackageRun.registered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPackageRun.registered

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCompiledPackage.success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCompiledPackage.success

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCompiledPackage.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCompiledPackage.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCompiledPackage.grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCompiledPackage.grouped

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCompiledPackage.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCompiledPackage.single

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrPrefix.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrPrefix.refl

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrPrefix.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrPrefix.trans

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrPrefix.shorten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrPrefix.shorten

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrPrefix.previous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrPrefix.previous

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrPrefix.same_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrPrefix.same_level

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrPrefix.same_oracle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrPrefix.same_oracle

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrPrefix.poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrPrefix.poly

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrPrefix.children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrPrefix.children

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrPrefix.layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrPrefix.layer

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrFrames.earlier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrFrames.earlier

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrFrames.current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrFrames.current

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrFrames.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrFrames.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrFrames.steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrFrames.steps

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrFrames.causal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrFrames.causal

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrFrames.child_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrFrames.child_frame

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrFrames.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrFrames.valid

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrLayer.preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrLayer.preserves

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrLayer.series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrLayer.series

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrLayer.matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrLayer.matching

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrLayer.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrLayer.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrSweep.preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrSweep.preserves

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrSweep.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrSweep.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrSweep.all_layers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrSweep.all_layers

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrSampler.stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrSampler.stage

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrSampler.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrSampler.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrSampler.passed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrSampler.passed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrSampler.extends_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrSampler.extends_input

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrSampler.package' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrSampler.package

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLookupSampler.passed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLookupSampler.passed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLookupSampler.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLookupSampler.recorded

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDeltaSampler.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDeltaSampler.recorded

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDeltaSampler.layers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDeltaSampler.layers

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDeltaSampler.inspect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDeltaSampler.inspect

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLookupReplay.weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLookupReplay.weights

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLookupReplay.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLookupReplay.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLookupReplay.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLookupReplay.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLookupReplay.aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLookupReplay.aligned

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestTerminalWriter.address' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestTerminalWriter.address

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestTerminalWriter.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestTerminalWriter.recover

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestTerminalWriter.direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestTerminalWriter.direct

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestTerminalWriter.preserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestTerminalWriter.preserved

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestTerminalWriter.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestTerminalWriter.frame

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBranchProducer.written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBranchProducer.written

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBranchProducer.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBranchProducer.terminal

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBranchProducer.same_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBranchProducer.same_packet

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBranchProducer.exact_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBranchProducer.exact_run

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBranchProducer.success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBranchProducer.success

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBranchProducer.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBranchProducer.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestBranchProducer.aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestBranchProducer.aligned

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLookupReady.ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLookupReady.ready

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLookupReady.installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLookupReady.installed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPreludePair.good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPreludePair.good

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPreludePair.raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPreludePair.raw

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPreludePair.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPreludePair.checked

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPackagePrelude.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPackagePrelude.both

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPackagePrelude.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPackagePrelude.checked

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPathHeader.early' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPathHeader.early

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPathHeader.standalone_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPathHeader.standalone_root

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPathHeader.parent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPathHeader.parent_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPathHeader.single_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPathHeader.single_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCompiledGkr.prelude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCompiledGkr.prelude

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCompiledGkr.executed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCompiledGkr.executed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCompiledGkr.bound_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCompiledGkr.bound_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCompiledGkr.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCompiledGkr.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCompiledGkr.grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCompiledGkr.grouped

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCompiledGkr.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCompiledGkr.single

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCommitPlan.allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCommitPlan.allowed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCommitPlan.matches_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCommitPlan.matches_roots

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCommitPlan.header_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCommitPlan.header_eq

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestProducerPair.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestProducerPair.split

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestProducerPair.branches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestProducerPair.branches

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestProducerPair.exact_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestProducerPair.exact_log

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCompiledWriter.attached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCompiledWriter.attached

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCompiledWriter.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCompiledWriter.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCompiledWriter.grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCompiledWriter.grouped

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCompiledWriter.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCompiledWriter.single

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestWorldReader.configured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestWorldReader.configured

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestWorldReader.resized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestWorldReader.resized

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestWorldReader.sampled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestWorldReader.sampled

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestWorldReader.reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestWorldReader.reads

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestReaderPair.readers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestReaderPair.readers

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestReaderPair.linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestReaderPair.linked

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageRegistry.sampled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageRegistry.sampled

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageRegistry.exact_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageRegistry.exact_entry

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageRegistry.registered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageRegistry.registered

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestReaderSetup.readers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestReaderSetup.readers

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestReaderSetup.run_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestReaderSetup.run_iff

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestReaderSetup.linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestReaderSetup.linked

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRecipeSelection.single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRecipeSelection.single

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRecipeSelection.early' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRecipeSelection.early

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRecipeSelection.independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRecipeSelection.independent

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRecipeSelection.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRecipeSelection.selected

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRegisteredWriter.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRegisteredWriter.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRegisteredWriter.grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRegisteredWriter.grouped

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRegisteredWriter.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRegisteredWriter.single

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDestinations.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDestinations.checked

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDestinations.compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDestinations.compatible

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDestinations.separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDestinations.separate

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDestinations.necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDestinations.necessary

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDestinations.criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDestinations.criterion

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDenseRanks.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDenseRanks.unique

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDenseRanks.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDenseRanks.within

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDenseRanks.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDenseRanks.fits

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDenseRanks.ordered_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDenseRanks.ordered_index

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDenseRanks.unique_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDenseRanks.unique_index

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDenseRanks.row_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDenseRanks.row_fits

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDenseRanks.gap_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDenseRanks.gap_fits

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDenseBook.assigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDenseBook.assigned

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDenseBook.separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDenseBook.separated

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDenseBook.passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDenseBook.passes

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDenseRows.card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDenseRows.card

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDenseRows.bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDenseRows.bijective

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDenseRows.number' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDenseRows.number

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDenseRows.assigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDenseRows.assigned

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDenseStage.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDenseStage.checked

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDenseStage.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDenseStage.source

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDenseStage.offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDenseStage.offset

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCheckedRoutes.dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCheckedRoutes.dense

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCheckedRoutes.resized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCheckedRoutes.resized

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCheckedRoutes.routes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCheckedRoutes.routes

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCheckedRoutes.automatic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCheckedRoutes.automatic

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStaticChecks.resized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStaticChecks.resized

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStaticChecks.retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStaticChecks.retained

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStaticChecks.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStaticChecks.regular

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStaticChecks.checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStaticChecks.checks

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStaticWriter.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStaticWriter.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStaticWriter.grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStaticWriter.grouped

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStaticWriter.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStaticWriter.single

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEncodedReader.written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEncodedReader.written

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEncodedReader.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEncodedReader.fits

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEncodedReader.recovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEncodedReader.recovered

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEncodedReader.from_symbols' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEncodedReader.from_symbols

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEncodedReader.uses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEncodedReader.uses

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEncodedReader.resized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEncodedReader.resized

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEncodedReader.retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEncodedReader.retained

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEncodedReader.at_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEncodedReader.at_prefix

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEncodedReader.challenges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEncodedReader.challenges

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEncodedStage.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEncodedStage.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEncodedStage.header' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEncodedStage.header

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEncodedStage.sampled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEncodedStage.sampled

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEncodedStage.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEncodedStage.fits

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEncodedPackage.encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEncodedPackage.encoded

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEncodedPackage.compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEncodedPackage.compatible

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEncodedRecipe.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEncodedRecipe.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEncodedRecipe.compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEncodedRecipe.compatible

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEncodedSetup.same_layout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEncodedSetup.same_layout

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEncodedSetup.derive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEncodedSetup.derive

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEncodedSetup.checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEncodedSetup.checks

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEncodedSymbols.roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEncodedSymbols.roundtrip

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEncodedSymbols.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEncodedSymbols.complete

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEncodedSymbols.injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEncodedSymbols.injective

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEncodedWriter.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEncodedWriter.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEncodedWriter.grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEncodedWriter.grouped

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEncodedWriter.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEncodedWriter.single

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDenominators.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDenominators.value

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDenominators.exact_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDenominators.exact_row

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDenominators.exact_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDenominators.exact_tree

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDenominators.criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDenominators.criterion

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDenominators.automatic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDenominators.automatic

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDenominatorPair.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDenominatorPair.accepted

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDenominatorPair.exact_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDenominatorPair.exact_pair

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestDenominatorPair.automatic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestDenominatorPair.automatic

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGuardedProducer.history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGuardedProducer.history

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGuardedProducer.exact_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGuardedProducer.exact_run

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGuardedProducer.recipe_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGuardedProducer.recipe_run

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGuardedProducer.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGuardedProducer.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGuardedChecks.derive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGuardedChecks.derive

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGuardedChecks.checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGuardedChecks.checks

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGuardedWriter.of_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGuardedWriter.of_valid

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGuardedWriter.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGuardedWriter.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGuardedWriter.grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGuardedWriter.grouped

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGuardedWriter.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGuardedWriter.single

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSparseSource.agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSparseSource.agrees

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSparseSource.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSparseSource.read

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSparseSource.active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSparseSource.active

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSparseSource.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSparseSource.stable

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSparsePadding.constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSparsePadding.constant

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSparsePadding.inactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSparsePadding.inactive

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSparsePadding.padded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSparsePadding.padded

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSparsePadding.criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSparsePadding.criterion

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSparsePadding.histogram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSparsePadding.histogram

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSparseRecipe.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSparseRecipe.selected

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSparseRecipe.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSparseRecipe.valid

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSparseRecipe.no_rejection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSparseRecipe.no_rejection

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSparseRecipe.memories' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSparseRecipe.memories

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSparseRecipe.roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSparseRecipe.roots

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRetryPosition.locate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRetryPosition.locate

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRetryPosition.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRetryPosition.recorded

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRetryInspect.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRetryInspect.certified

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRetryInspect.safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRetryInspect.safe

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRetryInspect.recovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRetryInspect.recovered

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRetryRisk.trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRetryRisk.trial

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRetryRisk.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRetryRisk.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPaddingCandidates.small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPaddingCandidates.small

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPaddingCandidates.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPaddingCandidates.count

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPaddingCandidates.empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPaddingCandidates.empty

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPaddingCandidates.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPaddingCandidates.covers

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPaddingRisk.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPaddingRisk.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPaddingRisk.avoids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPaddingRisk.avoids

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestPaddingRisk.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestPaddingRisk.branch

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGuardRisk.retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGuardRisk.retained

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGuardRisk.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGuardRisk.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGuardBudget.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGuardBudget.numeric

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGuardBudget.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGuardBudget.bounded

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGuardBudget.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGuardBudget.total

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGuardCompletion.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGuardCompletion.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGuardCompletion.grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGuardCompletion.grouped

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGuardCompletion.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGuardCompletion.single

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestScalarLoss.missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestScalarLoss.missing

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestScalarLoss.posterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestScalarLoss.posterior

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestScalarSearch.sameStream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestScalarSearch.sameStream

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestScalarSearch.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestScalarSearch.charge

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestScalarSearch.search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestScalarSearch.search

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageExposure.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageExposure.read

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageExposure.stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageExposure.stage

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageExposure.combined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageExposure.combined

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageRisk.seqCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageRisk.seqCost

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageRisk.scalarCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageRisk.scalarCost

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageRisk.stageCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageRisk.stageCost

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageRisk.packageCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageRisk.packageCost

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageRisk.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageRisk.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRootProgram.computed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRootProgram.computed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRootSelector.exact_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRootSelector.exact_cost

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRootSelector.single_cost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRootSelector.single_cost

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRootSelector.cap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRootSelector.cap

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSelectedRisk.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSelectedRisk.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRootRisk.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRootRisk.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRootRisk.registered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRootRisk.registered

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageHistory.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageHistory.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestStageHistory.ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestStageHistory.ready

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSampleCompletion.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSampleCompletion.charge

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSampleCompletion.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSampleCompletion.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSampleCompletion.grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSampleCompletion.grouped

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestSampleCompletion.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestSampleCompletion.single

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestProgress.ret' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestProgress.ret

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestProgress.seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestProgress.seq

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestProgress.of_run' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestProgress.of_run

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestProgress.run_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestProgress.run_of

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestProgress.request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestProgress.request

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestFirstTry.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestFirstTry.accepted

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestFirstTry.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestFirstTry.first

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestFirstTry.allRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestFirstTry.allRows

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrProgress.series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrProgress.series

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrProgress.layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrProgress.layer

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrProgress.layers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrProgress.layers

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestGkrProgress.generate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestGkrProgress.generate

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestProducerProgress.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestProducerProgress.branch

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestProducerProgress.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestProducerProgress.both

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestFirstGuard.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestFirstGuard.recorded

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestFirstGuard.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestFirstGuard.branch

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestProducerRisk.included' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestProducerRisk.included

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestProducerRisk.success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestProducerRisk.success

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestProducerRisk.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestProducerRisk.bounded

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestProducerCompletion.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestProducerCompletion.verified

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestProducerCompletion.grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestProducerCompletion.grouped

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestProducerCompletion.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestProducerCompletion.single

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLookupCost.child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLookupCost.child

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLookupCost.retries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLookupCost.retries

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLookupCost.tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLookupCost.tables

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLookupCost.series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLookupCost.series

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLookupCost.layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLookupCost.layer

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLookupCost.layers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLookupCost.layers

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestLookupCost.gkr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestLookupCost.gkr

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestProducerCost.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestProducerCost.branch

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestProducerCost.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestProducerCost.pair

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestProducerCost.failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestProducerCost.failure

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRetryExtension.reciprocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRetryExtension.reciprocal

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRetryExtension.groups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRetryExtension.groups

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRetryExtension.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRetryExtension.branch

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRetryExtension.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRetryExtension.pair

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRetryExtension.guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRetryExtension.guarded

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestJointHistory.logs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestJointHistory.logs

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestJointHistory.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestJointHistory.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRootSelector.Row.exact_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRootSelector.Row.exact_cost

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestFourRoots.standalone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestFourRoots.standalone

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestFourRoots.computed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestFourRoots.computed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRootSchedule.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRootSchedule.root

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRootSchedule.exact_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRootSchedule.exact_run

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestFixedSampling.selected_job' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestFixedSampling.selected_job

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestFixedSampling.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestFixedSampling.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestAddress.address' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestAddress.address

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestAddress.lane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestAddress.lane

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestAddress.moved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestAddress.moved

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRechain.empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRechain.empty

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRechain.high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRechain.high

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRechain.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRechain.same

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRechain.retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRechain.retained

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRechain.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRechain.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestChainPosition.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestChainPosition.branch

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestChainPosition.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestChainPosition.pair

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRefresh.plans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRefresh.plans

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRefresh.installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRefresh.installed

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestMatch.program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestMatch.program

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestMatch.ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestMatch.ready

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestMatch.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestMatch.fits

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestMatch.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestMatch.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestMatchedSampling.automatic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestMatchedSampling.automatic

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestMatchedSampling.filled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestMatchedSampling.filled

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRecipeRisk.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRecipeRisk.selected

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRecipeRisk.matched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRecipeRisk.matched

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRecipeRisk.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRecipeRisk.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRecipeRisk.flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRecipeRisk.flat

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRegistryUpdate.template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRegistryUpdate.template

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRegistryUpdate.packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRegistryUpdate.packet

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRegistryPlacement.original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRegistryPlacement.original

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRegistryPlacement.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRegistryPlacement.transfer

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRegistryPlacement.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRegistryPlacement.fits

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRegistryPlacement.available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRegistryPlacement.available

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRegistryPlacement.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRegistryPlacement.selected

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRegistryPlacement.other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRegistryPlacement.other

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEarlyRoots.single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEarlyRoots.single

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEarlyRoots.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEarlyRoots.stable

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestEarlyRoots.producer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestEarlyRoots.producer

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRegistryReplay.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRegistryReplay.selected

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRegistryReplay.roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRegistryReplay.roots

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRegistryReplay.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRegistryReplay.replay

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestCombinedRun.execute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestCombinedRun.execute

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRegistryRun.registered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRegistryRun.registered

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRegistryRisk.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRegistryRisk.bound

/-- info: 'FormalProof4FHE.HasteBoots.WhirHonestRegistryRisk.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirHonestRegistryRisk.single

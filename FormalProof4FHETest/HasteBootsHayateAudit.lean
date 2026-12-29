module
import FormalProof4FHETest.HasteBootsHayateEvaluator
import all FormalProof4FHE.HasteBoots.HayateWiredJournal
import all FormalProof4FHE.HasteBoots.HayateExecutionJournal
import all FormalProof4FHE.HasteBoots.HayateConcrete
import all FormalProof4FHE.HasteBoots.HayateConcretePublicResult
import all FormalProof4FHE.HasteBoots.HayateConcretePublicSecurity
import all FormalProof4FHE.HasteBoots.HayateResourceComparison
import all FormalProof4FHE.HasteBoots.HayateConcreteProgram
import all FormalProof4FHE.HasteBoots.HayateBatchFold
import all FormalProof4FHE.HasteBoots.HayateOpening
import all FormalProof4FHE.HasteBoots.HayateGoldSix
import all FormalProof4FHE.HasteBoots.HayateFiatShamir
import all FormalProof4FHE.HasteBoots.HayateReplay
import all FormalProof4FHE.HasteBoots.HayateQuantumBatchFold
import all FormalProof4FHE.HasteBoots.HayateQuantumOpening
import all FormalProof4FHE.HasteBoots.HayateQuantumSparse
import all FormalProof4FHE.HasteBoots.HayateMerkle
import all FormalProof4FHE.HasteBoots.HayateRounds
import all FormalProof4FHE.HasteBoots.HayateQuery
import all FormalProof4FHE.HasteBoots.HayateFold
import all FormalProof4FHE.HasteBoots.HayateOod
import all FormalProof4FHE.HasteBoots.HayateEta
import all FormalProof4FHE.HasteBoots.HayateTape
import all FormalProof4FHE.HasteBoots.HayateQuantumFold
import all FormalProof4FHE.HasteBoots.HayateProfiles
import all FormalProof4FHE.HasteBoots.HayateChecks
import all FormalProof4FHE.HasteBoots.HayateCandidates
import all FormalProof4FHE.HasteBoots.HayateSumcheck
import all FormalProof4FHE.HasteBoots.HayateShift
import all FormalProof4FHE.HasteBoots.HayateWhir
import all FormalProof4FHE.HasteBoots.HayateBundles
import all FormalProof4FHE.HasteBoots.HayateKey
import all FormalProof4FHE.HasteBoots.HayateStream
import all FormalProof4FHE.HasteBoots.HayateRowTests
import all FormalProof4FHE.HasteBoots.HayateLifted
import all FormalProof4FHE.HasteBoots.HayateSparse
import all FormalProof4FHE.HasteBoots.HayateCosts
import all FormalProof4FHE.HasteBoots.HayatePcs
import all FormalProof4FHE.HasteBoots.HayateCube
import all FormalProof4FHE.HasteBoots.HayateCoins
import all FormalProof4FHE.HasteBoots.HayateScript
import all FormalProof4FHE.HasteBoots.HayateVerifier
import all FormalProof4FHE.HasteBoots.HayateLoop
import all FormalProof4FHE.HasteBoots.HayateBatchScript
import all FormalProof4FHE.HasteBoots.HayateSumcheckScript
import all FormalProof4FHE.HasteBoots.HayateWhirScript
import all FormalProof4FHE.HasteBoots.HayateFront
import all FormalProof4FHE.HasteBoots.HayateRowScript
import all FormalProof4FHE.HasteBoots.HayateOpeningScript
import all FormalProof4FHE.HasteBoots.HayateStage
import all FormalProof4FHE.HasteBoots.HayateQuantumPcs
import all FormalProof4FHE.HasteBoots.HayateLookup
import all FormalProof4FHE.HasteBoots.HayateCubic
import all FormalProof4FHE.HasteBoots.HayateProductLayer
import all FormalProof4FHE.HasteBoots.HayateProductTree
import all FormalProof4FHE.HasteBoots.HayateGrand
import all FormalProof4FHE.HasteBoots.HayateGkr
import all FormalProof4FHE.HasteBoots.HayatePullback
import all FormalProof4FHE.HasteBoots.HayateStack
import all FormalProof4FHE.HasteBoots.HayateRegistry
import all FormalProof4FHE.HasteBoots.HayateShared
import all FormalProof4FHE.HasteBoots.HayateAtomic
import all FormalProof4FHE.HasteBoots.HayatePacked
import all FormalProof4FHE.HasteBoots.HayateZero
import all FormalProof4FHE.HasteBoots.HayateBase
import all FormalProof4FHE.HasteBoots.HayateMatrix
import all FormalProof4FHE.HasteBoots.HayateHadamard
import all FormalProof4FHE.HasteBoots.HayateCollect
import all FormalProof4FHE.HasteBoots.HayateProducts
import all FormalProof4FHE.HasteBoots.HayateComponent
import all FormalProof4FHE.HasteBoots.HayateRole
import all FormalProof4FHE.HasteBoots.HayateEquality
import all FormalProof4FHE.HasteBoots.HayateSchedule
import all FormalProof4FHE.HasteBoots.HayateNative
import all FormalProof4FHE.HasteBoots.HayateArgument
import all FormalProof4FHE.HasteBoots.HayateRadix
import all FormalProof4FHE.HasteBoots.HayateComparison
import all FormalProof4FHE.HasteBoots.HayateProjection
import all FormalProof4FHE.HasteBoots.HayateTransform
import all FormalProof4FHE.HasteBoots.HayateGate
import all FormalProof4FHE.HasteBoots.HayateRotation
import all FormalProof4FHE.HasteBoots.HayateSwitch
import all FormalProof4FHE.HasteBoots.HayateCircuit
import all FormalProof4FHE.HasteBoots.HayateSecurity
import all FormalProof4FHE.HasteBoots.HayateSingle
import all FormalProof4FHE.HasteBoots.HayateWired
import all FormalProof4FHE.HasteBoots.HayateAddress
import all FormalProof4FHE.HasteBoots.HayateSession
import all FormalProof4FHE.HasteBoots.HayateOrder
import all FormalProof4FHE.HasteBoots.HayateFrames
import all FormalProof4FHE.HasteBoots.HayateWire
import all FormalProof4FHE.HasteBoots.HayateStops
import all FormalProof4FHE.HasteBoots.HayateInterrupt
import all FormalProof4FHE.HasteBoots.HayateTable
import all FormalProof4FHE.HasteBoots.HayateHalting
import all FormalProof4FHE.HasteBoots.HayatePositions
import all FormalProof4FHE.HasteBoots.HayatePartition
import all FormalProof4FHE.HasteBoots.HayatePrior
import all FormalProof4FHE.HasteBoots.HayateOverlap
import all FormalProof4FHE.HasteBoots.HayateSeeds
import all FormalProof4FHE.HasteBoots.HayatePaths
import all FormalProof4FHE.HasteBoots.HayateIndex
import all FormalProof4FHE.HasteBoots.HayateChildren
import all FormalProof4FHE.HasteBoots.HayateSequential
import all FormalProof4FHE.HasteBoots.HayateDispatch
import all FormalProof4FHE.HasteBoots.HayateFramed
import all FormalProof4FHE.HasteBoots.HayatePartial
import all FormalProof4FHE.HasteBoots.HayateReader
import all FormalProof4FHE.HasteBoots.HayateExecution
import all FormalProof4FHE.HasteBoots.HayateLocations
import all FormalProof4FHE.HasteBoots.HayateRouting
import all FormalProof4FHE.HasteBoots.HayateMapping
import all FormalProof4FHE.HasteBoots.HayateAffine
import all FormalProof4FHE.HasteBoots.HayateKeyMap
import all FormalProof4FHE.HasteBoots.HayateMainMap
import all FormalProof4FHE.HasteBoots.HayateRotationMap
import all FormalProof4FHE.HasteBoots.HayateCertified
import all FormalProof4FHE.HasteBoots.HayatePublic
import all FormalProof4FHE.HasteBoots.HayateKnowledge
import all FormalProof4FHE.HasteBoots.HayateInteraction
import all FormalProof4FHE.HasteBoots.HayateInteractive
import all FormalProof4FHE.HasteBoots.HayateCompiler
import all FormalProof4FHE.HasteBoots.HayateGuide
import all FormalProof4FHE.HasteBoots.HayateBatchPrefix
import all FormalProof4FHE.HasteBoots.HayateWhirPrefix
import all FormalProof4FHE.HasteBoots.HayatePackedPrefix
import all FormalProof4FHE.HasteBoots.HayateCubicPrefix
import all FormalProof4FHE.HasteBoots.HayateGkrPrefix
import all FormalProof4FHE.HasteBoots.HayateOpeningPrefix
import all FormalProof4FHE.HasteBoots.HayateStagePrefix
import all FormalProof4FHE.HasteBoots.HayatePresentation
import all FormalProof4FHE.HasteBoots.HayateRolePrefix
import all FormalProof4FHE.HasteBoots.HayateComponentPrefix
import all FormalProof4FHE.HasteBoots.HayateNativePrefix
import all FormalProof4FHE.HasteBoots.HayateVisible
import all FormalProof4FHE.HasteBoots.HayateAnnounce
import all FormalProof4FHE.HasteBoots.HayateTyped
import all FormalProof4FHE.HasteBoots.HayateDecoding
import all FormalProof4FHE.HasteBoots.HayateBound
import all FormalProof4FHE.HasteBoots.HayateTransitions
import all FormalProof4FHE.HasteBoots.HayateAdaptive
import all FormalProof4FHE.HasteBoots.HayateEvaluator
import all FormalProof4FHE.HasteBoots.HayateExtractor
import all FormalProof4FHE.HasteBoots.HayateAnnotations
import all FormalProof4FHE.HasteBoots.HayateRepresentable
import all FormalProof4FHE.HasteBoots.HayatePackets
import all FormalProof4FHE.HasteBoots.HayateAttached
import all FormalProof4FHE.HasteBoots.HayateLeaves
import all FormalProof4FHE.HasteBoots.HayateBlocks
import all FormalProof4FHE.HasteBoots.HayateFetch
import all FormalProof4FHE.HasteBoots.HayateMultiproof
import all FormalProof4FHE.HasteBoots.HayateRoots
import all FormalProof4FHE.HasteBoots.HayateTables
import all FormalProof4FHE.HasteBoots.HayateInitial
import all FormalProof4FHE.HasteBoots.HayateSuffix
import all FormalProof4FHE.HasteBoots.HayateVerification
import all FormalProof4FHE.HasteBoots.HayateAuthenticated
import all FormalProof4FHE.HasteBoots.HayateCommitted
import all FormalProof4FHE.HasteBoots.HayateBinding
import all FormalProof4FHE.HasteBoots.HayateSnapshots
import all FormalProof4FHE.HasteBoots.HayateDeclarations
import all FormalProof4FHE.HasteBoots.HayateDatabase
import all FormalProof4FHE.HasteBoots.HayateReadout
import all FormalProof4FHE.HasteBoots.HayateCommutation
import all FormalProof4FHE.HasteBoots.HayateOneOracle
import all FormalProof4FHE.HasteBoots.HayateRecording
import all FormalProof4FHE.HasteBoots.HayateChain
import all FormalProof4FHE.HasteBoots.HayatePathCheck
import all FormalProof4FHE.HasteBoots.HayateConditions
import all FormalProof4FHE.HasteBoots.HayateVcErrors
import all FormalProof4FHE.HasteBoots.HayateVcSecurity
import all FormalProof4FHE.HasteBoots.HayateVcPrice
import all FormalProof4FHE.HasteBoots.HayateExpansion
import all FormalProof4FHE.HasteBoots.HayateCompact
import all FormalProof4FHE.HasteBoots.HayateDomain
import all FormalProof4FHE.HasteBoots.HayateMaterialize
import all FormalProof4FHE.HasteBoots.HayateHonest
import all FormalProof4FHE.HasteBoots.HayateVcTree
import all FormalProof4FHE.HasteBoots.HayateWave
import all FormalProof4FHE.HasteBoots.HayateAverage
import all FormalProof4FHE.HasteBoots.HayateSelection
import all FormalProof4FHE.HasteBoots.HayateLayer
import all FormalProof4FHE.HasteBoots.HayateHybrid
import all FormalProof4FHE.HasteBoots.HayateFinding
import all FormalProof4FHE.HasteBoots.HayateChallenge
import all FormalProof4FHE.HasteBoots.HayateSide
import all FormalProof4FHE.HasteBoots.HayateSupport
import all FormalProof4FHE.HasteBoots.HayatePurification
import all FormalProof4FHE.HasteBoots.HayateTableQuery
import all FormalProof4FHE.HasteBoots.HayateTwoOracles
import all FormalProof4FHE.HasteBoots.HayateConsistency
import all FormalProof4FHE.HasteBoots.HayateLogTransfer
import all FormalProof4FHE.HasteBoots.HayateMeasurement
import all FormalProof4FHE.HasteBoots.HayateProbeFinding
import all FormalProof4FHE.HasteBoots.HayateQueryCosts
import all FormalProof4FHE.HasteBoots.HayateExceptions
import all FormalProof4FHE.HasteBoots.HayateRequests
import all FormalProof4FHE.HasteBoots.HayateTerminal
import all FormalProof4FHE.HasteBoots.HayateLogged
import all FormalProof4FHE.HasteBoots.HayateLogGame
import all FormalProof4FHE.HasteBoots.HayateTwoTables
import all FormalProof4FHE.HasteBoots.HayateRecheck
import all FormalProof4FHE.HasteBoots.HayateDraws
import all FormalProof4FHE.HasteBoots.HayateReplayPaths
import all FormalProof4FHE.HasteBoots.HayateReverify
import all FormalProof4FHE.HasteBoots.HayateReopen
import all FormalProof4FHE.HasteBoots.HayateErasure
import all FormalProof4FHE.HasteBoots.HayateErasedComponents
import all FormalProof4FHE.HasteBoots.HayateRebase
import all FormalProof4FHE.HasteBoots.HayateUpdates
import all FormalProof4FHE.HasteBoots.HayateFrontCheck
import all FormalProof4FHE.HasteBoots.HayatePins
import all FormalProof4FHE.HasteBoots.HayateLabels
import all FormalProof4FHE.HasteBoots.HayateFill
import all FormalProof4FHE.HasteBoots.HayateParcel
import all FormalProof4FHE.HasteBoots.HayateNamed
import all FormalProof4FHE.HasteBoots.HayateSchemas
import all FormalProof4FHE.HasteBoots.HayateOnce
import all FormalProof4FHE.HasteBoots.HayateIntegrity
import all FormalProof4FHE.HasteBoots.HayateGame
import all FormalProof4FHE.HasteBoots.HayateFollow
import all FormalProof4FHE.HasteBoots.HayateInstructions
import all FormalProof4FHE.HasteBoots.HayateAncestry
import all FormalProof4FHE.HasteBoots.HayateByteReader
import all FormalProof4FHE.HasteBoots.HayateWorkspace
import all FormalProof4FHE.HasteBoots.HayateRandomTape
import all FormalProof4FHE.HasteBoots.HayateMixed
import all FormalProof4FHE.HasteBoots.HayateXof
import all FormalProof4FHE.HasteBoots.HayateJoint
import all FormalProof4FHE.HasteBoots.HayateClean
import all FormalProof4FHE.HasteBoots.HayateXor
import all FormalProof4FHE.HasteBoots.HayateReversible
import all FormalProof4FHE.HasteBoots.HayateCoherent
import all FormalProof4FHE.HasteBoots.HayateOutcome
import all FormalProof4FHE.HasteBoots.HayateDomains
import all FormalProof4FHE.HasteBoots.HayateHashInputs
import all FormalProof4FHE.HasteBoots.HayateByteDomain
import all FormalProof4FHE.HasteBoots.HayateLaw
import all FormalProof4FHE.HasteBoots.HayateCarry
import all FormalProof4FHE.HasteBoots.HayatePost
import all FormalProof4FHE.HasteBoots.HayateDeferred
import all FormalProof4FHE.HasteBoots.HayateAfter
import all FormalProof4FHE.HasteBoots.HayateJournal
import all FormalProof4FHE.HasteBoots.HayateResult
import all FormalProof4FHE.HasteBoots.HayateObserved
import all FormalProof4FHE.HasteBoots.HayateByteCalls
import all FormalProof4FHE.HasteBoots.HayateMeasured
import all FormalProof4FHE.HasteBoots.HayateIdeal
import all FormalProof4FHE.HasteBoots.HayateExternal
import all FormalProof4FHE.HasteBoots.HayateHistory
import all FormalProof4FHE.HasteBoots.HayateChronology
import all FormalProof4FHE.HasteBoots.HayateParent
import all FormalProof4FHE.HasteBoots.HayateChild
import all FormalProof4FHE.HasteBoots.HayateOperations
import all FormalProof4FHE.HasteBoots.HayateDerivation
import all FormalProof4FHE.HasteBoots.HayateRoleHistory
import all FormalProof4FHE.HasteBoots.HayateTranscriptCheck
import all FormalProof4FHE.HasteBoots.HayateRefinement
import all FormalProof4FHE.HasteBoots.HayateByteSecurity
import all FormalProof4FHE.HasteBoots.HayateSplice
import all FormalProof4FHE.HasteBoots.HayateExtra
import all FormalProof4FHE.HasteBoots.HayateAdvice
import all FormalProof4FHE.HasteBoots.HayateLong
import all FormalProof4FHE.HasteBoots.HayateCollector
import all FormalProof4FHE.HasteBoots.HayateFieldRequest
import all FormalProof4FHE.HasteBoots.HayateXofReader
import all FormalProof4FHE.HasteBoots.HayateFiniteRead
import all FormalProof4FHE.HasteBoots.HayateFull
import all FormalProof4FHE.HasteBoots.HayateFullSecurity
import all FormalProof4FHE.HasteBoots.HayateCalls
import all FormalProof4FHE.HasteBoots.HayateFinitePath
import all FormalProof4FHE.HasteBoots.HayateRetries
import all FormalProof4FHE.HasteBoots.HayateActual
import all FormalProof4FHE.HasteBoots.HayateConformance
import all FormalProof4FHE.HasteBoots.HayatePq128
import all FormalProof4FHE.HasteBoots.HayateFullEvents
import all FormalProof4FHE.HasteBoots.HayateApplication
import all FormalProof4FHE.HasteBoots.HayateStreamField
import all FormalProof4FHE.HasteBoots.HayateReaderProgram
import all FormalProof4FHE.HasteBoots.HayateWordLoop
import all FormalProof4FHE.HasteBoots.HayateCallList
import all FormalProof4FHE.HasteBoots.HayateFlow
import all FormalProof4FHE.HasteBoots.HayateFlowState
import all FormalProof4FHE.HasteBoots.HayateFlowLinks
import all FormalProof4FHE.HasteBoots.HayateLedger
import all FormalProof4FHE.HasteBoots.HayateCommands
import all FormalProof4FHE.HasteBoots.HayateCommandStep
import all FormalProof4FHE.HasteBoots.HayateCommandRun
import all FormalProof4FHE.HasteBoots.HayateCommandSecurity
import all FormalProof4FHE.HasteBoots.HayateArchive
import all FormalProof4FHE.HasteBoots.HayatePublication
import all FormalProof4FHE.HasteBoots.HayateInspection
import all FormalProof4FHE.HasteBoots.HayateReference
import all FormalProof4FHE.HasteBoots.HayateRemoveInspection
import all FormalProof4FHE.HasteBoots.HayateReply
import all FormalProof4FHE.HasteBoots.HayateCosets
import all FormalProof4FHE.HasteBoots.HayateDrawPlan
import all FormalProof4FHE.HasteBoots.HayateDrawCharges
import all FormalProof4FHE.HasteBoots.HayateDrawSizes
import all FormalProof4FHE.HasteBoots.HayateTypedInput
import all FormalProof4FHE.HasteBoots.HayateIdentify
import all FormalProof4FHE.HasteBoots.HayateAnswers
import all FormalProof4FHE.HasteBoots.HayateTuplePair
import all FormalProof4FHE.HasteBoots.HayateDelivered
import all FormalProof4FHE.HasteBoots.HayateBranches
import all FormalProof4FHE.HasteBoots.HayateSubmissions
import all FormalProof4FHE.HasteBoots.HayateWhirMessages
import all FormalProof4FHE.HasteBoots.HayateOpeningMessages
import all FormalProof4FHE.HasteBoots.HayateStageMessages
import all FormalProof4FHE.HasteBoots.HayateAnnouncements
import all FormalProof4FHE.HasteBoots.HayatePublicMessages
import all FormalProof4FHE.HasteBoots.HayateScheduleCheck
import all FormalProof4FHE.HasteBoots.HayateDecodedCheck
import all FormalProof4FHE.HasteBoots.HayateChecked
import all FormalProof4FHE.HasteBoots.HayateMessageBytes
import all FormalProof4FHE.HasteBoots.HayatePayload
import all FormalProof4FHE.HasteBoots.HayateMessageRead
import all FormalProof4FHE.HasteBoots.HayateGkrMessages
import all FormalProof4FHE.HasteBoots.HayateMultiplicity
import all FormalProof4FHE.HasteBoots.HayatePackedMessages
import all FormalProof4FHE.HasteBoots.HayateReadWhir
import all FormalProof4FHE.HasteBoots.HayateReadRows
import all FormalProof4FHE.HasteBoots.HayateReadBatch
import all FormalProof4FHE.HasteBoots.HayateReadOpening
import all FormalProof4FHE.HasteBoots.HayateReadProducts
import all FormalProof4FHE.HasteBoots.HayateReadPhases
import all FormalProof4FHE.HasteBoots.HayateNativeReader
import all FormalProof4FHE.HasteBoots.HayateParsed
import all FormalProof4FHE.HasteBoots.HayateDeferredBytes
import all FormalProof4FHE.HasteBoots.HayateDeferredWeights
import all FormalProof4FHE.HasteBoots.HayateDeferredOrder
import all FormalProof4FHE.HasteBoots.HayateDeferredSum
import all FormalProof4FHE.HasteBoots.HayateDeferredPadding
import all FormalProof4FHE.HasteBoots.HayateDeferredLayout
import all FormalProof4FHE.HasteBoots.HayateDeferredStages
import all FormalProof4FHE.HasteBoots.HayateDeferredParser
import all FormalProof4FHE.HasteBoots.HayateSparseReader
import all FormalProof4FHE.HasteBoots.HayateSparseSecurity
import all FormalProof4FHE.HasteBoots.HayateDeferredEval
import all FormalProof4FHE.HasteBoots.HayateDeferredTop
import all FormalProof4FHE.HasteBoots.HayateLookupTables
import all FormalProof4FHE.HasteBoots.HayateLookupEntries
import all FormalProof4FHE.HasteBoots.HayateLookupRequests
import all FormalProof4FHE.HasteBoots.HayateLookupSources
import all FormalProof4FHE.HasteBoots.HayateLookupWire
import all FormalProof4FHE.HasteBoots.HayateLookupRead
import all FormalProof4FHE.HasteBoots.HayateLookupManifest
import all FormalProof4FHE.HasteBoots.HayateLookupCells
import all FormalProof4FHE.HasteBoots.HayateLookupDigits
import all FormalProof4FHE.HasteBoots.HayateLookupRecovery
import all FormalProof4FHE.HasteBoots.HayateRegistryReader
import all FormalProof4FHE.HasteBoots.HayateRegistrySecurity
import all FormalProof4FHE.HasteBoots.HayateGeometry
import all FormalProof4FHE.HasteBoots.HayateGeometryAddresses
import all FormalProof4FHE.HasteBoots.HayateGeometrySwitching
import all FormalProof4FHE.HasteBoots.HayateGeometryLayout
import all FormalProof4FHE.HasteBoots.HayateGeometryPlans
import all FormalProof4FHE.HasteBoots.HayateGeometryAnswers
import all FormalProof4FHE.HasteBoots.HayateGeometryBindings
import all FormalProof4FHE.HasteBoots.HayateGeometryReader
import all FormalProof4FHE.HasteBoots.HayateGeometrySecurity
import all FormalProof4FHE.HasteBoots.HayatePackedSource
import all FormalProof4FHE.HasteBoots.HayatePackedOrder
import all FormalProof4FHE.HasteBoots.HayatePackedFactors
import all FormalProof4FHE.HasteBoots.HayatePackedPublic
import all FormalProof4FHE.HasteBoots.HayatePackedSwitching
import all FormalProof4FHE.HasteBoots.HayatePackedExtraction
import all FormalProof4FHE.HasteBoots.HayatePackedBlindKey
import all FormalProof4FHE.HasteBoots.HayatePackedColumns
import all FormalProof4FHE.HasteBoots.HayatePackedRotation
import all FormalProof4FHE.HasteBoots.HayatePrefixProduct
import all FormalProof4FHE.HasteBoots.HayatePackedContinuity
import all FormalProof4FHE.HasteBoots.HayatePackedFused
import all FormalProof4FHE.HasteBoots.HayatePackedReader
import all FormalProof4FHE.HasteBoots.HayatePackedSecurity
import all FormalProof4FHE.HasteBoots.HayateRecognize
import all FormalProof4FHE.HasteBoots.HayateRecognizeLookup
import all FormalProof4FHE.HasteBoots.HayateLookupRoutes
import all FormalProof4FHE.HasteBoots.HayateLookupColumns
import all FormalProof4FHE.HasteBoots.HayateLookupBackend
import all FormalProof4FHE.HasteBoots.HayatePackedCertificates
import all FormalProof4FHE.HasteBoots.HayatePackedSingle
import all FormalProof4FHE.HasteBoots.HayateReadSlots
import all FormalProof4FHE.HasteBoots.HayateClaimReader
import all FormalProof4FHE.HasteBoots.HayateClaimPlans
import all FormalProof4FHE.HasteBoots.HayateClaimSingle
import all FormalProof4FHE.HasteBoots.HayateClaimBatch
import all FormalProof4FHE.HasteBoots.HayateClaimBinding
import all FormalProof4FHE.HasteBoots.HayateClaimRoles
import all FormalProof4FHE.HasteBoots.HayateClaimCheck
import all FormalProof4FHE.HasteBoots.HayateClaimSecurity
import all FormalProof4FHE.HasteBoots.HayateManifestRead
import all FormalProof4FHE.HasteBoots.HayateManifestReplies
import all FormalProof4FHE.HasteBoots.HayateDigestLog
import all FormalProof4FHE.HasteBoots.HayateRecordedNames
import all FormalProof4FHE.HasteBoots.HayateParameterLog
import all FormalProof4FHE.HasteBoots.HayateLookupLog
import all FormalProof4FHE.HasteBoots.HayateLoggedReader
import all FormalProof4FHE.HasteBoots.HayateLoggedSecurity
import all FormalProof4FHE.HasteBoots.HayateStageOrder
import all FormalProof4FHE.HasteBoots.HayateStageCost
import all FormalProof4FHE.HasteBoots.HayateStageHeight
import all FormalProof4FHE.HasteBoots.HayateOpeningCosts
import all FormalProof4FHE.HasteBoots.HayateStageQueries
import all FormalProof4FHE.HasteBoots.HayateStageView
import all FormalProof4FHE.HasteBoots.HayateStageReceipt
import all FormalProof4FHE.HasteBoots.HayateStageLimits
import all FormalProof4FHE.HasteBoots.HayateTerminalAnswers
import all FormalProof4FHE.HasteBoots.HayateFirstSource
import all FormalProof4FHE.HasteBoots.HayateTerminalMessages
import all FormalProof4FHE.HasteBoots.HayateTerminalRecovery
import all FormalProof4FHE.HasteBoots.HayateScalarMatrix
import all FormalProof4FHE.HasteBoots.HayateScalarQuery
import all FormalProof4FHE.HasteBoots.HayateScalarWeights
import all FormalProof4FHE.HasteBoots.HayateScalarPull
import all FormalProof4FHE.HasteBoots.HayatePointTape
import all FormalProof4FHE.HasteBoots.HayateLookupPoint
import all FormalProof4FHE.HasteBoots.HayateGateProjection
import all FormalProof4FHE.HasteBoots.HayateProjectionGuard
import all FormalProof4FHE.HasteBoots.HayateRepeatedWord
import all FormalProof4FHE.HasteBoots.HayateTableAliases
import all FormalProof4FHE.HasteBoots.HayateSourceOrder
import all FormalProof4FHE.HasteBoots.HayateSourceGeometry
import all FormalProof4FHE.HasteBoots.HayateSourceSelection
import all FormalProof4FHE.HasteBoots.HayateSourcePull
import all FormalProof4FHE.HasteBoots.HayateSourceCoverage
import all FormalProof4FHE.HasteBoots.HayateViewRows
import all FormalProof4FHE.HasteBoots.HayateLookupView
import all FormalProof4FHE.HasteBoots.HayateViewScan
import all FormalProof4FHE.HasteBoots.HayateOpeningIndex
import all FormalProof4FHE.HasteBoots.HayateViewContext
import all FormalProof4FHE.HasteBoots.HayateObservedView
import all FormalProof4FHE.HasteBoots.HayateViewPages
import all FormalProof4FHE.HasteBoots.HayateNativeViews
import all FormalProof4FHE.HasteBoots.HayateViewCheck
import all FormalProof4FHE.HasteBoots.HayateScalarRow
import all FormalProof4FHE.HasteBoots.HayateScalarSource
import all FormalProof4FHE.HasteBoots.HayateScalarLocal
import all FormalProof4FHE.HasteBoots.HayateProjectedSources
import all FormalProof4FHE.HasteBoots.HayateTerminalLeaf
import all FormalProof4FHE.HasteBoots.HayateOpenedLeaf
import all FormalProof4FHE.HasteBoots.HayateObservedLeaf
import all FormalProof4FHE.HasteBoots.HayateLeafPages
import all FormalProof4FHE.HasteBoots.HayateNativeLeaves
import all FormalProof4FHE.HasteBoots.HayateLeafCheck
import all FormalProof4FHE.HasteBoots.HayateLeafSecurity
import all FormalProof4FHE.HasteBoots.HayateDelayed
import all FormalProof4FHE.HasteBoots.HayateDelayedSupply
import all FormalProof4FHE.HasteBoots.HayateJointOrder
import all FormalProof4FHE.HasteBoots.HayatePublicLayout
import all FormalProof4FHE.HasteBoots.HayateStatementWords
import all FormalProof4FHE.HasteBoots.HayateSetupBytes
import all FormalProof4FHE.HasteBoots.HayateParentBytes
import all FormalProof4FHE.HasteBoots.HayateParentRoots
import all FormalProof4FHE.HasteBoots.HayatePublicClaim
import all FormalProof4FHE.HasteBoots.HayateStatementReader
import all FormalProof4FHE.HasteBoots.HayateStatementTransfer
import all FormalProof4FHE.HasteBoots.HayateStatementSecurity
import all FormalProof4FHE.HasteBoots.HayateStatementMatch
import all FormalProof4FHE.HasteBoots.HayateFrameCheck
import all FormalProof4FHE.HasteBoots.HayateFixedBytes
import all FormalProof4FHE.HasteBoots.HayateOpeningPage
import all FormalProof4FHE.HasteBoots.HayateStatementEvidence
import all FormalProof4FHE.HasteBoots.HayateStatementAudit
import all FormalProof4FHE.HasteBoots.HayateParentOrder
import all FormalProof4FHE.HasteBoots.HayateBookOrder
import all FormalProof4FHE.HasteBoots.HayateStatementPair
import all FormalProof4FHE.HasteBoots.HayateProfileResult
import all FormalProof4FHE.HasteBoots.HayateCombinedPages
import all FormalProof4FHE.HasteBoots.HayateProfileBytes
import all FormalProof4FHE.HasteBoots.HayateParameterBytes
import all FormalProof4FHE.HasteBoots.HayateProfileHeader
import all FormalProof4FHE.HasteBoots.HayateParameterReceipt
import all FormalProof4FHE.HasteBoots.HayateProfileGuard
import all FormalProof4FHE.HasteBoots.HayateProfileRun
import all FormalProof4FHE.HasteBoots.HayateProfileSecurity
import all FormalProof4FHE.HasteBoots.HayateOpeningHeader
import all FormalProof4FHE.HasteBoots.HayateNativeHeaders
import all FormalProof4FHE.HasteBoots.HayateRootEvidence
import all FormalProof4FHE.HasteBoots.HayateCommandOrigin
import all FormalProof4FHE.HasteBoots.HayateBookOrigin
import all FormalProof4FHE.HasteBoots.HayateStatementContinuity
import all FormalProof4FHE.HasteBoots.HayateStatementPages
import all FormalProof4FHE.HasteBoots.HayateSetupEvidence
import all FormalProof4FHE.HasteBoots.HayateFixedProfile
import all FormalProof4FHE.HasteBoots.HayateWireSelectors
import all FormalProof4FHE.HasteBoots.HayateWireFrames
import all FormalProof4FHE.HasteBoots.HayateWirePacket
import all FormalProof4FHE.HasteBoots.HayateWireRisk
import all FormalProof4FHE.HasteBoots.HayateWireSecurity
import all FormalProof4FHE.HasteBoots.HayateWireBytes
import all FormalProof4FHE.HasteBoots.HayateWirePlaintext
import all FormalProof4FHE.HasteBoots.HayateOracleSetup
import all FormalProof4FHE.HasteBoots.HayateDriverMap
import all FormalProof4FHE.HasteBoots.HayatePrefetch
import all FormalProof4FHE.HasteBoots.HayateParameterSizes
import all FormalProof4FHE.HasteBoots.HayateSetupDriver
import all FormalProof4FHE.HasteBoots.HayateSetupResult
import all FormalProof4FHE.HasteBoots.HayateHashProgram
import all FormalProof4FHE.HasteBoots.HayateHashDriver
import all FormalProof4FHE.HasteBoots.HayateTreeRun
import all FormalProof4FHE.HasteBoots.HayateTreePage
import all FormalProof4FHE.HasteBoots.HayateKeyCodewords
import all FormalProof4FHE.HasteBoots.HayateHashList
import all FormalProof4FHE.HasteBoots.HayateKeyGroup
import all FormalProof4FHE.HasteBoots.HayateKeyShape
import all FormalProof4FHE.HasteBoots.HayateGroupPins
import all FormalProof4FHE.HasteBoots.HayateKeySections
import all FormalProof4FHE.HasteBoots.HayateKeyPair
import all FormalProof4FHE.HasteBoots.HayatePreprocess
import all FormalProof4FHE.HasteBoots.HayateKeyMatch
import all FormalProof4FHE.HasteBoots.HayatePreprocessed
import all FormalProof4FHE.HasteBoots.HayateOnline
import all FormalProof4FHE.HasteBoots.HayateOnlineGuard
import all FormalProof4FHE.HasteBoots.HayateCheckedPaths
import all FormalProof4FHE.HasteBoots.HayateOnlineResult
import all FormalProof4FHE.HasteBoots.HayateOnlineSecurity
import all FormalProof4FHE.HasteBoots.HayateFirstHash
import all FormalProof4FHE.HasteBoots.HayateDriverHistory
import all FormalProof4FHE.HasteBoots.HayatePublicStart
import all FormalProof4FHE.HasteBoots.HayatePublicPaths
import all FormalProof4FHE.HasteBoots.HayateOnlineComparison
import all FormalProof4FHE.HasteBoots.HayatePublicResult
import all FormalProof4FHE.HasteBoots.HayatePublicSecurity
import all FormalProof4FHE.HasteBoots.HayateWireEvents
import all FormalProof4FHE.HasteBoots.HayatePublicProgram
import all FormalProof4FHE.HasteBoots.HayateSetupTrace
import all FormalProof4FHE.HasteBoots.HayatePublicTrace
import all FormalProof4FHE.HasteBoots.HayatePublicInspection
import all FormalProof4FHE.HasteBoots.HayateKeyTransform
import all FormalProof4FHE.HasteBoots.HayateKeyEvaluation
import all FormalProof4FHE.HasteBoots.HayateKeyCommitments
import all FormalProof4FHE.HasteBoots.HayateLayerTrace
import all FormalProof4FHE.HasteBoots.HayateKeyLevels
import all FormalProof4FHE.HasteBoots.HayateSetupReplay
import all FormalProof4FHE.HasteBoots.HayateStoredKey
import all FormalProof4FHE.HasteBoots.HayateStoredRows
import all FormalProof4FHE.HasteBoots.HayateStoredSetup
import all FormalProof4FHE.HasteBoots.HayateStoredPins
import all FormalProof4FHE.HasteBoots.HayateOpeningGrowth
import all FormalProof4FHE.HasteBoots.HayateReceiptGrowth
import all FormalProof4FHE.HasteBoots.HayateProofBook
import all FormalProof4FHE.HasteBoots.HayateOnlineGrowth
import all FormalProof4FHE.HasteBoots.HayateProofGuard
import all FormalProof4FHE.HasteBoots.HayateSuffixCapture
import all FormalProof4FHE.HasteBoots.HayateProofOnly
import all FormalProof4FHE.HasteBoots.HayateSuffixEvents
import all FormalProof4FHE.HasteBoots.HayateProofRecord
import all FormalProof4FHE.HasteBoots.HayateProofWires
import all FormalProof4FHE.HasteBoots.HayateProofSecurity
import all FormalProof4FHE.HasteBoots.HayateProofProgram
import all FormalProof4FHE.HasteBoots.HayateSkipLocal
import all FormalProof4FHE.HasteBoots.HayateQueryRun
import all FormalProof4FHE.HasteBoots.HayateQueryLog
import all FormalProof4FHE.HasteBoots.HayateQueryEvents
import all FormalProof4FHE.HasteBoots.HayateQueryRefinement
import all FormalProof4FHE.HasteBoots.HayateQueryPq128
import all FormalProof4FHE.HasteBoots.HayateCallSecurity
import all FormalProof4FHE.HasteBoots.HayateCallBudget
import all FormalProof4FHE.HasteBoots.HayateMeter
import all FormalProof4FHE.HasteBoots.HayateMeterRun
import all FormalProof4FHE.HasteBoots.HayateMetered
import all FormalProof4FHE.HasteBoots.HayateMeterBook
import all FormalProof4FHE.HasteBoots.HayateBudgetEvents
import all FormalProof4FHE.HasteBoots.HayateBudgetSecurity
import all FormalProof4FHE.HasteBoots.HayateBudgetProgram
import all FormalProof4FHE.HasteBoots.HayateBudgetSetup
import all FormalProof4FHE.HasteBoots.HayateRetryPositions
import all FormalProof4FHE.HasteBoots.HayateRetrySplit
import all FormalProof4FHE.HasteBoots.HayateRetryBoundary
import all FormalProof4FHE.HasteBoots.HayateProfileRecognition
import all FormalProof4FHE.HasteBoots.HayateFixtureOrder
import all FormalProof4FHE.HasteBoots.HayateFixtureData
import all FormalProof4FHE.HasteBoots.HayateFixtureReader
import all FormalProof4FHE.HasteBoots.HayateFixtureWire
import all FormalProof4FHE.HasteBoots.HayateFixture
import all FormalProof4FHE.HasteBoots.HayateRetry

/-! Regression checks on the numerical certificates, field, local
    reductions and quantum bounds for the two HayateBoots layouts. -/

/-- info: 'FormalProof4FHE.HasteBoots.HayateBatchFold.Requests.initial_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBatchFold.Requests.initial_difference

/-- info: 'FormalProof4FHE.HasteBoots.HayateBatchFold.Requests.terminal_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBatchFold.Requests.terminal_true

/-- info: 'FormalProof4FHE.HasteBoots.HayateBatchFold.Requests.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBatchFold.Requests.sound

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpening.lift_fold_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpening.lift_fold_bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpening.plain_fold_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpening.plain_fold_bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpening.Plain.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpening.Plain.sound

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpening.Lifted.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpening.Lifted.sound

/-- info: 'FormalProof4FHE.HasteBoots.HayateGoldSix.irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGoldSix.irreducible

/-- info: 'FormalProof4FHE.HasteBoots.HayateGoldSix.basis_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGoldSix.basis_power

/-- info: 'FormalProof4FHE.HasteBoots.HayateGoldSix.card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGoldSix.card

/-- info: 'FormalProof4FHE.HasteBoots.HayateGoldSix.descriptor_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGoldSix.descriptor_eq

/-- info: 'FormalProof4FHE.HasteBoots.HayateGoldSix.assemble_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGoldSix.assemble_index

/-- info: 'FormalProof4FHE.HasteBoots.HayateGoldSix.shared_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGoldSix.shared_completion

/-- info: 'FormalProof4FHE.HasteBoots.HayateGoldSix.eventual_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGoldSix.eventual_uniform

/-- info: 'FormalProof4FHE.HasteBoots.HayateGoldSix.scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGoldSix.scalar

/-- info: 'FormalProof4FHE.HasteBoots.HayateFiatShamir.projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFiatShamir.projection

/-- info: 'FormalProof4FHE.HasteBoots.HayateFiatShamir.find' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFiatShamir.find

/-- info: 'FormalProof4FHE.HasteBoots.HayateFiatShamir.find_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFiatShamir.find_any

/-- info: 'FormalProof4FHE.HasteBoots.HayateFiatShamir.resample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFiatShamir.resample

/-- info: 'FormalProof4FHE.HasteBoots.HayateFiatShamir.conditioned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFiatShamir.conditioned

/-- info: 'FormalProof4FHE.HasteBoots.HayateReplay.Machine.causal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReplay.Machine.causal

/-- info: 'FormalProof4FHE.HasteBoots.HayateReplay.Machine.hitsIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReplay.Machine.hitsIn

/-- info: 'FormalProof4FHE.HasteBoots.HayateReplay.Machine.quantumIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReplay.Machine.quantumIn

/-- info: 'FormalProof4FHE.HasteBoots.HayateReplay.scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReplay.scaled

/-- info: 'FormalProof4FHE.HasteBoots.HayateQuantumBatchFold.step_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQuantumBatchFold.step_loss

/-- info: 'FormalProof4FHE.HasteBoots.HayateQuantumBatchFold.result_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQuantumBatchFold.result_shape

/-- info: 'FormalProof4FHE.HasteBoots.HayateQuantumBatchFold.sound_of_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQuantumBatchFold.sound_of_decode

/-- info: 'FormalProof4FHE.HasteBoots.HayateQuantumOpening.step_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQuantumOpening.step_loss

/-- info: 'FormalProof4FHE.HasteBoots.HayateQuantumOpening.loss_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQuantumOpening.loss_rate

/-- info: 'FormalProof4FHE.HasteBoots.HayateQuantumOpening.linked_bound_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQuantumOpening.linked_bound_in

/-- info: 'FormalProof4FHE.HasteBoots.HayateQuantumSparse.Format.finalShape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQuantumSparse.Format.finalShape

/-- info: 'FormalProof4FHE.HasteBoots.HayateQuantumSparse.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQuantumSparse.sound

/-- info: 'FormalProof4FHE.HasteBoots.HayateQuantumSparse.pq128_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQuantumSparse.pq128_cost

/-- info: 'FormalProof4FHE.HasteBoots.HayateMerkle.pq128_indexed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMerkle.pq128_indexed

/-- info: 'FormalProof4FHE.HasteBoots.HayateMerkle.profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMerkle.profiles

/-- info: 'FormalProof4FHE.HasteBoots.WhirCounting.close_list_numerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirCounting.close_list_numerator

/-- info: 'FormalProof4FHE.HasteBoots.WhirOrdinary.gold_line_of_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirOrdinary.gold_line_of_card

/-- info: 'FormalProof4FHE.HasteBoots.HayateRounds.coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRounds.coverage

/-- info: 'FormalProof4FHE.HasteBoots.HayateRounds.Checked.list_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRounds.Checked.list_bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateRounds.Checked.listed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRounds.Checked.listed

/-- info: 'FormalProof4FHE.HasteBoots.HayateRounds.Checked.line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRounds.Checked.line

/-- info: 'FormalProof4FHE.HasteBoots.HayateQuery.hits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQuery.hits_iff

/-- info: 'FormalProof4FHE.HasteBoots.HayateQuery.rate_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQuery.rate_le

/-- info: 'FormalProof4FHE.HasteBoots.HayateQuery.classical_trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQuery.classical_trial

/-- info: 'FormalProof4FHE.HasteBoots.HayateQuery.powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQuery.powers

/-- info: 'FormalProof4FHE.HasteBoots.HayateQuery.quantum_pq128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQuery.quantum_pq128

/-- info: 'FormalProof4FHE.HasteBoots.HayateFold.rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFold.rows

/-- info: 'FormalProof4FHE.HasteBoots.HayateFold.Params.independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFold.Params.independent

/-- info: 'FormalProof4FHE.HasteBoots.HayateOod.pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOod.pairs

/-- info: 'FormalProof4FHE.HasteBoots.HayateOod.scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOod.scalar

/-- info: 'FormalProof4FHE.HasteBoots.HayateOod.bundled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOod.bundled

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaInterpolation.interpolant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaInterpolation.interpolant

/-- info: 'FormalProof4FHE.HasteBoots.WhirEtaCounting.power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirEtaCounting.power

/-- info: 'FormalProof4FHE.HasteBoots.HayateEta.key_schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateEta.key_schedule

/-- info: 'FormalProof4FHE.HasteBoots.HayateEta.limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateEta.limit

/-- info: 'FormalProof4FHE.HasteBoots.HayateEta.key_switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateEta.key_switch

/-- info: 'FormalProof4FHE.HasteBoots.HayateTape.raw_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTape.raw_law

/-- info: 'FormalProof4FHE.HasteBoots.HayateTape.sextic_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTape.sextic_law

/-- info: 'FormalProof4FHE.HasteBoots.HayateTape.shortage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTape.shortage

/-- info: 'FormalProof4FHE.HasteBoots.HayateTape.risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTape.risk

/-- info: 'FormalProof4FHE.HasteBoots.HayateQuantumFold.quantum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQuantumFold.quantum

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfiles.one_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfiles.one_round

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfiles.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfiles.both

/-- info: 'FormalProof4FHE.HasteBoots.HayateChecks.Plan.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChecks.Plan.bounded

/-- info: 'FormalProof4FHE.HasteBoots.HayateCandidates.Book.clash_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCandidates.Book.clash_count

/-- info: 'FormalProof4FHE.HasteBoots.HayateCandidates.Book.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCandidates.Book.unique

/-- info: 'FormalProof4FHE.HasteBoots.HayateCandidates.pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCandidates.pull

/-- info: 'FormalProof4FHE.HasteBoots.HayateSumcheck.risk_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSumcheck.risk_count

/-- info: 'FormalProof4FHE.HasteBoots.HayateSumcheck.backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSumcheck.backward

/-- info: 'FormalProof4FHE.HasteBoots.HayateShift.Points.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateShift.Points.equation

/-- info: 'FormalProof4FHE.HasteBoots.HayateShift.Points.unshift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateShift.Points.unshift

/-- info: 'FormalProof4FHE.HasteBoots.HayateWhir.Round.back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWhir.Round.back

/-- info: 'FormalProof4FHE.HasteBoots.HayateWhir.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWhir.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateWhir.quantum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWhir.quantum

/-- info: 'FormalProof4FHE.HasteBoots.HayateBundles.Code.list_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBundles.Code.list_bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateBundles.Code.collisions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBundles.Code.collisions

/-- info: 'FormalProof4FHE.HasteBoots.HayateBundles.Code.source_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBundles.Code.source_eq

/-- info: 'FormalProof4FHE.HasteBoots.HayateKey.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKey.bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateKey.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKey.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateStream.reverseScan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStream.reverseScan

/-- info: 'FormalProof4FHE.HasteBoots.HayateStream.values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStream.values

/-- info: 'FormalProof4FHE.HasteBoots.HayateStream.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStream.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateRowTests.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRowTests.count

/-- info: 'FormalProof4FHE.HasteBoots.HayateRowTests.risk_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRowTests.risk_prefix

/-- info: 'FormalProof4FHE.HasteBoots.HayateRowTests.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRowTests.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateLifted.Data.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLifted.Data.equation

/-- info: 'FormalProof4FHE.HasteBoots.HayateLifted.Data.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLifted.Data.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateLifted.Data.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLifted.Data.unique

/-- info: 'FormalProof4FHE.HasteBoots.HayateSparse.Trace.public_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSparse.Trace.public_state

/-- info: 'FormalProof4FHE.HasteBoots.HayateSparse.Trace.cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSparse.Trace.cost

/-- info: 'FormalProof4FHE.HasteBoots.HayateSparse.Trace.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSparse.Trace.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateCosts.weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCosts.weighted

/-- info: 'FormalProof4FHE.HasteBoots.HayateCosts.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCosts.bounded

/-- info: 'FormalProof4FHE.HasteBoots.HayatePcs.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePcs.initial

/-- info: 'FormalProof4FHE.HasteBoots.HayatePcs.Main.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePcs.Main.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayatePcs.Key.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePcs.Key.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayatePcs.quantum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePcs.quantum

/-- info: 'FormalProof4FHE.HasteBoots.HayateCube.Valid.shifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCube.Valid.shifts

/-- info: 'FormalProof4FHE.HasteBoots.HayateCube.round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCube.round

/-- info: 'FormalProof4FHE.HasteBoots.HayateCube.deep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCube.deep

/-- info: 'FormalProof4FHE.HasteBoots.HayateCube.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCube.terminal

/-- info: 'FormalProof4FHE.HasteBoots.HayateCoins.atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCoins.atom

/-- info: 'FormalProof4FHE.HasteBoots.HayateCoins.cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCoins.cost

/-- info: 'FormalProof4FHE.HasteBoots.HayateCoins.Fold.rate_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCoins.Fold.rate_le

/-- info: 'FormalProof4FHE.HasteBoots.HayateCoins.Fold.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCoins.Fold.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateScript.Script.current_light' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScript.Script.current_light

/-- info: 'FormalProof4FHE.HasteBoots.HayateScript.Runs.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScript.Runs.replay

/-- info: 'FormalProof4FHE.HasteBoots.HayateVerifier.wide_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVerifier.wide_count

/-- info: 'FormalProof4FHE.HasteBoots.HayateVerifier.Format.runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVerifier.Format.runs

/-- info: 'FormalProof4FHE.HasteBoots.HayateVerifier.Format.priced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVerifier.Format.priced

/-- info: 'FormalProof4FHE.HasteBoots.HayateLoop.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLoop.recorded

/-- info: 'FormalProof4FHE.HasteBoots.HayateBatchScript.Batch.causal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBatchScript.Batch.causal

/-- info: 'FormalProof4FHE.HasteBoots.HayateBatchScript.Batch.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBatchScript.Batch.recorded

/-- info: 'FormalProof4FHE.HasteBoots.HayateSumcheckScript.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSumcheckScript.recorded

/-- info: 'FormalProof4FHE.HasteBoots.HayateWhirScript.Proof.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWhirScript.Proof.recorded

/-- info: 'FormalProof4FHE.HasteBoots.HayateWhirScript.Proof.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWhirScript.Proof.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateFront.Head.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFront.Head.recorded

/-- info: 'FormalProof4FHE.HasteBoots.HayateFront.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFront.valid

/-- info: 'FormalProof4FHE.HasteBoots.HayateRowScript.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRowScript.recorded

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningScript.plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningScript.plain

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningScript.lifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningScript.lifted

/-- info: 'FormalProof4FHE.HasteBoots.HayateStage.Stage.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStage.Stage.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateStage.counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStage.counts

/-- info: 'FormalProof4FHE.HasteBoots.HayateStage.fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStage.fit

/-- info: 'FormalProof4FHE.HasteBoots.HayateQuantumPcs.Channel.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQuantumPcs.Channel.bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateQuantumPcs.price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQuantumPcs.price

/-- info: 'FormalProof4FHE.HasteBoots.HayateQuantumPcs.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQuantumPcs.both

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookup.hash_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookup.hash_count

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookup.roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookup.roots

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookup.second_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookup.second_count

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookup.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookup.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookup.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookup.total

/-- info: 'FormalProof4FHE.HasteBoots.HayateCubic.horner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCubic.horner

/-- info: 'FormalProof4FHE.HasteBoots.HayateCubic.boolean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCubic.boolean

/-- info: 'FormalProof4FHE.HasteBoots.HayateCubic.Bank.cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCubic.Bank.cubic

/-- info: 'FormalProof4FHE.HasteBoots.HayateCubic.Bank.endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCubic.Bank.endpoints

/-- info: 'FormalProof4FHE.HasteBoots.HayateCubic.Bank.bad_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCubic.Bank.bad_count

/-- info: 'FormalProof4FHE.HasteBoots.HayateCubic.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCubic.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateProductLayer.loss_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProductLayer.loss_count

/-- info: 'FormalProof4FHE.HasteBoots.HayateProductLayer.read_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProductLayer.read_children

/-- info: 'FormalProof4FHE.HasteBoots.HayateProductLayer.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProductLayer.first

/-- info: 'FormalProof4FHE.HasteBoots.HayateProductLayer.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProductLayer.last

/-- info: 'FormalProof4FHE.HasteBoots.HayateProductLayer.Proof.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProductLayer.Proof.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateProductTree.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProductTree.count

/-- info: 'FormalProof4FHE.HasteBoots.HayateProductTree.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProductTree.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateProductTree.risk_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProductTree.risk_exact

/-- info: 'FormalProof4FHE.HasteBoots.HayateProductTree.risk_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProductTree.risk_le

/-- info: 'FormalProof4FHE.HasteBoots.HayateGrand.no_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGrand.no_overflow

/-- info: 'FormalProof4FHE.HasteBoots.HayateGrand.Job.clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGrand.Job.clean

/-- info: 'FormalProof4FHE.HasteBoots.HayateGrand.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGrand.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateGkr.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGkr.count

/-- info: 'FormalProof4FHE.HasteBoots.HayateGkr.Data.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGkr.Data.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateGkr.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGkr.budget

/-- info: 'FormalProof4FHE.HasteBoots.HayatePullback.reconstruct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePullback.reconstruct

/-- info: 'FormalProof4FHE.HasteBoots.HayatePullback.Pull.eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePullback.Pull.eval

/-- info: 'FormalProof4FHE.HasteBoots.HayatePullback.projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePullback.projection

/-- info: 'FormalProof4FHE.HasteBoots.HayatePullback.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePullback.decoded

/-- info: 'FormalProof4FHE.HasteBoots.HayateStack.projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStack.projection

/-- info: 'FormalProof4FHE.HasteBoots.HayateStack.padded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStack.padded

/-- info: 'FormalProof4FHE.HasteBoots.HayateStack.Layout.eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStack.Layout.eval

/-- info: 'FormalProof4FHE.HasteBoots.HayateStack.profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStack.profiles

/-- info: 'FormalProof4FHE.HasteBoots.HayateRegistry.Column.eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRegistry.Column.eval

/-- info: 'FormalProof4FHE.HasteBoots.HayateRegistry.Registry.View.authentic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRegistry.Registry.View.authentic

/-- info: 'FormalProof4FHE.HasteBoots.HayateRegistry.Statement.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRegistry.Statement.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateRegistry.same_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRegistry.same_row

/-- info: 'FormalProof4FHE.HasteBoots.HayateRegistry.Registry.View.addresses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRegistry.Registry.View.addresses

/-- info: 'FormalProof4FHE.HasteBoots.HayateShared.Family.price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateShared.Family.price

/-- info: 'FormalProof4FHE.HasteBoots.HayateShared.Family.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateShared.Family.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateShared.folded_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateShared.folded_product

/-- info: 'FormalProof4FHE.HasteBoots.HayateAtomic.index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAtomic.index

/-- info: 'FormalProof4FHE.HasteBoots.HayateAtomic.first_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAtomic.first_order

/-- info: 'FormalProof4FHE.HasteBoots.HayateAtomic.from_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAtomic.from_uniform

/-- info: 'FormalProof4FHE.HasteBoots.HayateAtomic.price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAtomic.price

/-- info: 'FormalProof4FHE.HasteBoots.HayateAtomic.clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAtomic.clean

/-- info: 'FormalProof4FHE.HasteBoots.HayatePacked.Shape.price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePacked.Shape.price

/-- info: 'FormalProof4FHE.HasteBoots.HayatePacked.Shape.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePacked.Shape.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateZero.points_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateZero.points_price

/-- info: 'FormalProof4FHE.HasteBoots.HayateZero.Proof.mixing_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateZero.Proof.mixing_price

/-- info: 'FormalProof4FHE.HasteBoots.HayateZero.Proof.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateZero.Proof.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateZero.Proof.checked_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateZero.Proof.checked_sources

/-- info: 'FormalProof4FHE.HasteBoots.HayateBase.coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBase.coefficients

/-- info: 'FormalProof4FHE.HasteBoots.HayateBase.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBase.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateBase.pq128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBase.pq128

/-- info: 'FormalProof4FHE.HasteBoots.HayateMatrix.combinations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMatrix.combinations

/-- info: 'FormalProof4FHE.HasteBoots.HayateMatrix.Link.eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMatrix.Link.eval

/-- info: 'FormalProof4FHE.HasteBoots.HayateMatrix.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMatrix.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateHadamard.expression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHadamard.expression

/-- info: 'FormalProof4FHE.HasteBoots.HayateHadamard.commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHadamard.commute

/-- info: 'FormalProof4FHE.HasteBoots.HayateHadamard.Data.folded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHadamard.Data.folded

/-- info: 'FormalProof4FHE.HasteBoots.HayateHadamard.Data.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHadamard.Data.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateCollect.individual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCollect.individual

/-- info: 'FormalProof4FHE.HasteBoots.HayateProducts.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProducts.count

/-- info: 'FormalProof4FHE.HasteBoots.HayateProducts.Proof.of_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProducts.Proof.of_stage

/-- info: 'FormalProof4FHE.HasteBoots.HayateComponent.Component.thenDo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateComponent.Component.thenDo

/-- info: 'FormalProof4FHE.HasteBoots.HayateComponent.Component.array' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateComponent.Component.array

/-- info: 'FormalProof4FHE.HasteBoots.HayateRole.Role.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRole.Role.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateRole.Role.safe_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRole.Role.safe_loss

/-- info: 'FormalProof4FHE.HasteBoots.HayateEquality.vanish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateEquality.vanish

/-- info: 'FormalProof4FHE.HasteBoots.HayateEquality.Track.sizes' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateEquality.Track.sizes

/-- info: 'FormalProof4FHE.HasteBoots.HayateEquality.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateEquality.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateSchedule.counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSchedule.counts

/-- info: 'FormalProof4FHE.HasteBoots.HayateSchedule.observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSchedule.observed

/-- info: 'FormalProof4FHE.HasteBoots.HayateSchedule.price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSchedule.price

/-- info: 'FormalProof4FHE.HasteBoots.HayateNative.Batch.limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNative.Batch.limits

/-- info: 'FormalProof4FHE.HasteBoots.HayateNative.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNative.budget

/-- info: 'FormalProof4FHE.HasteBoots.HayateArgument.Channel.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateArgument.Channel.bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateArgument.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateArgument.both

/-- info: 'FormalProof4FHE.HasteBoots.HayateArgument.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateArgument.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateArgument.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateArgument.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.packed_allowance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.packed_allowance

/-- info: 'FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.virtualBatchFold_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity.virtualBatchFold_support

/-- info: 'FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.prefixBatchFold_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity.prefixBatchFold_rows

/-- info: 'FormalProof4FHE.HasteBoots.HayateRadix.canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRadix.canonical

/-- info: 'FormalProof4FHE.HasteBoots.HayateRadix.ByteChecks.small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRadix.ByteChecks.small

/-- info: 'FormalProof4FHE.HasteBoots.HayateRadix.ByteChecks.top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRadix.ByteChecks.top

/-- info: 'FormalProof4FHE.HasteBoots.HayateRadix.byte_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRadix.byte_bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateRadix.bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRadix.bytes

/-- info: 'FormalProof4FHE.HasteBoots.HayateRadix.ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRadix.ends

/-- info: 'FormalProof4FHE.HasteBoots.HayateRadix.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRadix.step

/-- info: 'FormalProof4FHE.HasteBoots.HayateRadix.key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRadix.key

/-- info: 'FormalProof4FHE.HasteBoots.HayateComparison.get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateComparison.get

/-- info: 'FormalProof4FHE.HasteBoots.HayateComparison.Main.checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateComparison.Main.checks

/-- info: 'FormalProof4FHE.HasteBoots.HayateComparison.Switch.checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateComparison.Switch.checks

/-- info: 'FormalProof4FHE.HasteBoots.HayateProjection.atZero.equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProjection.atZero.equal

/-- info: 'FormalProof4FHE.HasteBoots.HayateProjection.atProduct.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProjection.atProduct.mul

/-- info: 'FormalProof4FHE.HasteBoots.HayateProjection.atSum.sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProjection.atSum.sum

/-- info: 'FormalProof4FHE.HasteBoots.HayateProjection.halves_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProjection.halves_order

/-- info: 'FormalProof4FHE.HasteBoots.HayateProjection.atDouble.sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProjection.atDouble.sum

/-- info: 'FormalProof4FHE.HasteBoots.HayateTransform.MainDigits.decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTransform.MainDigits.decode

/-- info: 'FormalProof4FHE.HasteBoots.HayateTransform.KeyDigits.decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTransform.KeyDigits.decode

/-- info: 'FormalProof4FHE.HasteBoots.HayateTransform.External.coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTransform.External.coeff

/-- info: 'FormalProof4FHE.HasteBoots.HayateTransform.Increment.coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTransform.Increment.coeff

/-- info: 'FormalProof4FHE.HasteBoots.HayateTransform.Fused.rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTransform.Fused.rotate

/-- info: 'FormalProof4FHE.HasteBoots.HayateTransform.Prefix.rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTransform.Prefix.rotate

/-- info: 'FormalProof4FHE.HasteBoots.HayateGate.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGate.finish

/-- info: 'FormalProof4FHE.HasteBoots.HayateGate.BlindRows.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGate.BlindRows.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateGate.Main.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGate.Main.read

/-- info: 'FormalProof4FHE.HasteBoots.HayateGate.PaddedKeys.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGate.PaddedKeys.zero

/-- info: 'FormalProof4FHE.HasteBoots.HayateGate.Trace.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGate.Trace.step

/-- info: 'FormalProof4FHE.HasteBoots.HayateGate.Trace.blind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGate.Trace.blind

/-- info: 'FormalProof4FHE.HasteBoots.HayateGate.Trace.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGate.Trace.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayateGate.Trace.agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGate.Trace.agrees

/-- info: 'FormalProof4FHE.HasteBoots.HayateGate.Trace.exactTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGate.Trace.exactTrace

/-- info: 'FormalProof4FHE.HasteBoots.HayateGate.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGate.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateGate.faithful.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGate.faithful.result

/-- info: 'FormalProof4FHE.HasteBoots.HayateGate.BlindRows.certify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGate.BlindRows.certify

/-- info: 'FormalProof4FHE.HasteBoots.HayateRotation.Endpoints.link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRotation.Endpoints.link

/-- info: 'FormalProof4FHE.HasteBoots.HayateRotation.fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRotation.fused

/-- info: 'FormalProof4FHE.HasteBoots.HayateRotation.prefix_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRotation.prefix_link

/-- info: 'FormalProof4FHE.HasteBoots.HayateRotation.prefixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRotation.prefixed

/-- info: 'FormalProof4FHE.HasteBoots.HayateSwitch.Selected.extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSwitch.Selected.extract

/-- info: 'FormalProof4FHE.HasteBoots.HayateSwitch.uniqueDigits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSwitch.uniqueDigits

/-- info: 'FormalProof4FHE.HasteBoots.HayateSwitch.duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSwitch.duplicate

/-- info: 'FormalProof4FHE.HasteBoots.HayateSwitch.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSwitch.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateCircuit.Claim.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCircuit.Claim.finish

/-- info: 'FormalProof4FHE.HasteBoots.HayateCircuit.fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCircuit.fused

/-- info: 'FormalProof4FHE.HasteBoots.HayateCircuit.prefixLayout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCircuit.prefixLayout

/-- info: 'FormalProof4FHE.HasteBoots.HayateCircuit.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCircuit.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayateCircuit.Claim.faithful_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCircuit.Claim.faithful_of

/-- info: 'FormalProof4FHE.HasteBoots.HayateCircuit.Claim.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCircuit.Claim.result

/-- info: 'FormalProof4FHE.HasteBoots.HayateSecurity.coupled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSecurity.coupled

/-- info: 'FormalProof4FHE.HasteBoots.HayateSecurity.role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSecurity.role

/-- info: 'FormalProof4FHE.HasteBoots.HayateSecurity.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSecurity.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateSecurity.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSecurity.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateSecurity.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSecurity.transfer

/-- info: 'FormalProof4FHE.HasteBoots.HayateSecurity.pq128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSecurity.pq128

/-- info: 'FormalProof4FHE.HasteBoots.HayateSecurity.no_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSecurity.no_failure

/-- info: 'FormalProof4FHE.HasteBoots.HayateSingle.plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSingle.plain

/-- info: 'FormalProof4FHE.HasteBoots.HayateSingle.counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSingle.counts

/-- info: 'FormalProof4FHE.HasteBoots.HayateSingle.price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSingle.price

/-- info: 'FormalProof4FHE.HasteBoots.HayateSingle.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSingle.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateSingle.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSingle.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateWired.Submission.failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWired.Submission.failure

/-- info: 'FormalProof4FHE.HasteBoots.HayateWired.integrity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWired.integrity

/-- info: 'FormalProof4FHE.HasteBoots.HayateWired.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWired.total

/-- info: 'FormalProof4FHE.HasteBoots.HayateWired.pq128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWired.pq128

/-- info: 'FormalProof4FHE.HasteBoots.HayateWired.Submission.breach_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWired.Submission.breach_failure

/-- info: 'FormalProof4FHE.HasteBoots.HayateWired.trace_integrity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWired.trace_integrity

/-- info: 'FormalProof4FHE.HasteBoots.HayateAddress.Schedule.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAddress.Schedule.recorded

/-- info: 'FormalProof4FHE.HasteBoots.HayateAddress.Schedule.resolved_of_reader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAddress.Schedule.resolved_of_reader

/-- info: 'FormalProof4FHE.HasteBoots.HayateAddress.Schedule.current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAddress.Schedule.current

/-- info: 'FormalProof4FHE.HasteBoots.HayateAddress.Schedule.local_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAddress.Schedule.local_rate

/-- info: 'FormalProof4FHE.HasteBoots.HayateAddress.Schedule.unscaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAddress.Schedule.unscaled

/-- info: 'FormalProof4FHE.HasteBoots.HayateAddress.Schedule.priced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAddress.Schedule.priced

/-- info: 'FormalProof4FHE.HasteBoots.HayateSession.price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSession.price

/-- info: 'FormalProof4FHE.HasteBoots.HayateSession.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSession.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateSession.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSession.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateSession.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSession.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateSession.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSession.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateOrder.Transcript.before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOrder.Transcript.before

/-- info: 'FormalProof4FHE.HasteBoots.HayateOrder.Transcript.causal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOrder.Transcript.causal

/-- info: 'FormalProof4FHE.HasteBoots.HayateOrder.Transcript.raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOrder.Transcript.raw

/-- info: 'FormalProof4FHE.HasteBoots.HayateOrder.Transcript.previous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOrder.Transcript.previous

/-- info: 'FormalProof4FHE.HasteBoots.HayateOrder.Transcript.resolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOrder.Transcript.resolved

/-- info: 'FormalProof4FHE.HasteBoots.HayateFrames.Frames.prior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFrames.Frames.prior

/-- info: 'FormalProof4FHE.HasteBoots.HayateFrames.Frames.causal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFrames.Frames.causal

/-- info: 'FormalProof4FHE.HasteBoots.HayateFrames.Frames.earlier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFrames.Frames.earlier

/-- info: 'FormalProof4FHE.HasteBoots.HayateFrames.Frames.reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFrames.Frames.reached

/-- info: 'FormalProof4FHE.HasteBoots.HayateFrames.Frames.resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFrames.Frames.resolves

/-- info: 'FormalProof4FHE.HasteBoots.HayateWire.blocks_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWire.blocks_injective

/-- info: 'FormalProof4FHE.HasteBoots.HayateWire.bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWire.bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateWire.bytes_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWire.bytes_injective

/-- info: 'FormalProof4FHE.HasteBoots.HayateWire.address_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWire.address_injective

/-- info: 'FormalProof4FHE.HasteBoots.HayateStops.larger' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStops.larger

/-- info: 'FormalProof4FHE.HasteBoots.HayateStops.shortage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStops.shortage

/-- info: 'FormalProof4FHE.HasteBoots.HayateStops.short_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStops.short_rate

/-- info: 'FormalProof4FHE.HasteBoots.HayateStops.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStops.size

/-- info: 'FormalProof4FHE.HasteBoots.HayateStops.cancel_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStops.cancel_count

/-- info: 'FormalProof4FHE.HasteBoots.HayateStops.cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStops.cancel

/-- info: 'FormalProof4FHE.HasteBoots.HayateStops.reciprocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStops.reciprocal

/-- info: 'FormalProof4FHE.HasteBoots.HayateStops.rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStops.rate

/-- info: 'FormalProof4FHE.HasteBoots.HayateInterrupt.adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateInterrupt.adjacent

/-- info: 'FormalProof4FHE.HasteBoots.HayateInterrupt.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateInterrupt.within

/-- info: 'FormalProof4FHE.HasteBoots.HayateInterrupt.reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateInterrupt.reached

/-- info: 'FormalProof4FHE.HasteBoots.HayateInterrupt.incomplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateInterrupt.incomplete

/-- info: 'FormalProof4FHE.HasteBoots.HayateInterrupt.retried' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateInterrupt.retried

/-- info: 'FormalProof4FHE.HasteBoots.HayateInterrupt.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateInterrupt.total

/-- info: 'FormalProof4FHE.HasteBoots.HayateInterrupt.price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateInterrupt.price

/-- info: 'FormalProof4FHE.HasteBoots.HayateTable.entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTable.entry

/-- info: 'FormalProof4FHE.HasteBoots.HayateTable.rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTable.rows

/-- info: 'FormalProof4FHE.HasteBoots.HayateTable.reciprocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTable.reciprocal

/-- info: 'FormalProof4FHE.HasteBoots.HayateHalting.batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHalting.batch

/-- info: 'FormalProof4FHE.HasteBoots.HayateHalting.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHalting.single

/-- info: 'FormalProof4FHE.HasteBoots.HayateHalting.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHalting.budget

/-- info: 'FormalProof4FHE.HasteBoots.HayateHalting.combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHalting.combine

/-- info: 'FormalProof4FHE.HasteBoots.HayateHalting.price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHalting.price

/-- info: 'FormalProof4FHE.HasteBoots.HayateHalting.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHalting.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateHalting.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHalting.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateHalting.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHalting.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateHalting.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHalting.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayatePositions.pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePositions.pairs

/-- info: 'FormalProof4FHE.HasteBoots.HayatePositions.gkr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePositions.gkr

/-- info: 'FormalProof4FHE.HasteBoots.HayatePositions.role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePositions.role

/-- info: 'FormalProof4FHE.HasteBoots.HayatePositions.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePositions.pair

/-- info: 'FormalProof4FHE.HasteBoots.HayatePositions.retry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePositions.retry

/-- info: 'FormalProof4FHE.HasteBoots.HayatePartition.quarter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePartition.quarter

/-- info: 'FormalProof4FHE.HasteBoots.HayatePartition.separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePartition.separate

/-- info: 'FormalProof4FHE.HasteBoots.HayatePrior.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePrior.replay

/-- info: 'FormalProof4FHE.HasteBoots.HayatePrior.restricted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePrior.restricted

/-- info: 'FormalProof4FHE.HasteBoots.HayatePrior.find' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePrior.find

/-- info: 'FormalProof4FHE.HasteBoots.HayateOverlap.margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOverlap.margin

/-- info: 'FormalProof4FHE.HasteBoots.HayateOverlap.shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOverlap.shared

/-- info: 'FormalProof4FHE.HasteBoots.HayateOverlap.halted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOverlap.halted

/-- info: 'FormalProof4FHE.HasteBoots.HayateOverlap.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOverlap.first

/-- info: 'FormalProof4FHE.HasteBoots.HayateOverlap.second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOverlap.second

/-- info: 'FormalProof4FHE.HasteBoots.HayateSeeds.chance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSeeds.chance

/-- info: 'FormalProof4FHE.HasteBoots.HayateSeeds.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSeeds.recorded

/-- info: 'FormalProof4FHE.HasteBoots.HayateSeeds.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSeeds.one

/-- info: 'FormalProof4FHE.HasteBoots.HayateSeeds.two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSeeds.two

/-- info: 'FormalProof4FHE.HasteBoots.HayatePaths.history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePaths.history

/-- info: 'FormalProof4FHE.HasteBoots.HayatePaths.follows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePaths.follows

/-- info: 'FormalProof4FHE.HasteBoots.HayatePaths.supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePaths.supported

/-- info: 'FormalProof4FHE.HasteBoots.HayatePaths.supportedAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePaths.supportedAt

/-- info: 'FormalProof4FHE.HasteBoots.HayateIndex.Layout.injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateIndex.Layout.injective

/-- info: 'FormalProof4FHE.HasteBoots.HayateIndex.Layout.child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateIndex.Layout.child

/-- info: 'FormalProof4FHE.HasteBoots.HayateIndex.lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateIndex.lookup

/-- info: 'FormalProof4FHE.HasteBoots.HayateIndex.Located.once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateIndex.Located.once

/-- info: 'FormalProof4FHE.HasteBoots.HayateIndex.Located.overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateIndex.Located.overlap

/-- info: 'FormalProof4FHE.HasteBoots.HayateChildren.identify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChildren.identify

/-- info: 'FormalProof4FHE.HasteBoots.HayateChildren.lookup_ne_opening' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChildren.lookup_ne_opening

/-- info: 'FormalProof4FHE.HasteBoots.HayateChildren.parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChildren.parent

/-- info: 'FormalProof4FHE.HasteBoots.HayateChildren.Link.separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChildren.Link.separate

/-- info: 'FormalProof4FHE.HasteBoots.HayateChildren.Link.ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChildren.Link.ready

/-- info: 'FormalProof4FHE.HasteBoots.HayateSequential.margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSequential.margin

/-- info: 'FormalProof4FHE.HasteBoots.HayateSequential.combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSequential.combine

/-- info: 'FormalProof4FHE.HasteBoots.HayateSequential.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSequential.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateSequential.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSequential.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateSequential.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSequential.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateSequential.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSequential.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateDispatch.assigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDispatch.assigned

/-- info: 'FormalProof4FHE.HasteBoots.HayateDispatch.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDispatch.stable

/-- info: 'FormalProof4FHE.HasteBoots.HayateDispatch.Plan.prior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDispatch.Plan.prior

/-- info: 'FormalProof4FHE.HasteBoots.HayateDispatch.Plan.follows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDispatch.Plan.follows

/-- info: 'FormalProof4FHE.HasteBoots.HayateDispatch.Plan.causal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDispatch.Plan.causal

/-- info: 'FormalProof4FHE.HasteBoots.HayateFramed.uniqueBytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFramed.uniqueBytes

/-- info: 'FormalProof4FHE.HasteBoots.HayateFramed.previous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFramed.previous

/-- info: 'FormalProof4FHE.HasteBoots.HayateFramed.preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFramed.preserves

/-- info: 'FormalProof4FHE.HasteBoots.HayateFramed.restores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFramed.restores

/-- info: 'FormalProof4FHE.HasteBoots.HayateFramed.header' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFramed.header

/-- info: 'FormalProof4FHE.HasteBoots.HayateFramed.quotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFramed.quotes

/-- info: 'FormalProof4FHE.HasteBoots.HayateFramed.matched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFramed.matched

/-- info: 'FormalProof4FHE.HasteBoots.HayatePartial.shortage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePartial.shortage

/-- info: 'FormalProof4FHE.HasteBoots.HayatePartial.reciprocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePartial.reciprocal

/-- info: 'FormalProof4FHE.HasteBoots.HayatePartial.frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePartial.frozen

/-- info: 'FormalProof4FHE.HasteBoots.HayatePartial.atInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePartial.atInput

/-- info: 'FormalProof4FHE.HasteBoots.HayatePartial.retry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePartial.retry

/-- info: 'FormalProof4FHE.HasteBoots.HayatePartial.distinctAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePartial.distinctAt

/-- info: 'FormalProof4FHE.HasteBoots.HayatePartial.supportedAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePartial.supportedAt

/-- info: 'FormalProof4FHE.HasteBoots.HayateReader.fees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReader.fees

/-- info: 'FormalProof4FHE.HasteBoots.HayateReader.margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReader.margin

/-- info: 'FormalProof4FHE.HasteBoots.HayateReader.Reader.stopped_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReader.Reader.stopped_hit

/-- info: 'FormalProof4FHE.HasteBoots.HayateReader.Reader.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReader.Reader.stable

/-- info: 'FormalProof4FHE.HasteBoots.HayateReader.Reader.cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReader.Reader.cost

/-- info: 'FormalProof4FHE.HasteBoots.HayateReader.Reader.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReader.Reader.main

/-- info: 'FormalProof4FHE.HasteBoots.HayateReader.Reader.key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReader.Reader.key

/-- info: 'FormalProof4FHE.HasteBoots.HayateExecution.Replay.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExecution.Replay.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateExecution.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExecution.charge

/-- info: 'FormalProof4FHE.HasteBoots.HayateExecution.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExecution.sound

/-- info: 'FormalProof4FHE.HasteBoots.HayateExecution.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExecution.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateExecution.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExecution.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateExecution.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExecution.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateExecution.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExecution.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateLocations.side_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLocations.side_le

/-- info: 'FormalProof4FHE.HasteBoots.HayateLocations.unpack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLocations.unpack

/-- info: 'FormalProof4FHE.HasteBoots.HayateLocations.full' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLocations.full

/-- info: 'FormalProof4FHE.HasteBoots.HayateLocations.shared' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLocations.shared

/-- info: 'FormalProof4FHE.HasteBoots.HayateLocations.duplicate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLocations.duplicate

/-- info: 'FormalProof4FHE.HasteBoots.HayateLocations.active' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLocations.active

/-- info: 'FormalProof4FHE.HasteBoots.HayateLocations.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLocations.main

/-- info: 'FormalProof4FHE.HasteBoots.HayateLocations.key' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLocations.key

/-- info: 'FormalProof4FHE.HasteBoots.HayateRouting.native_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRouting.native_of

/-- info: 'FormalProof4FHE.HasteBoots.HayateRouting.pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRouting.pinned

/-- info: 'FormalProof4FHE.HasteBoots.HayateRouting.eval_literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRouting.eval_literal

/-- info: 'FormalProof4FHE.HasteBoots.HayateRouting.eval_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRouting.eval_wire

/-- info: 'FormalProof4FHE.HasteBoots.HayateRouting.eval_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRouting.eval_symbol

/-- info: 'FormalProof4FHE.HasteBoots.HayateRouting.routed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRouting.routed

/-- info: 'FormalProof4FHE.HasteBoots.HayateRouting.cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRouting.cell

/-- info: 'FormalProof4FHE.HasteBoots.HayateRouting.baseCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRouting.baseCell

/-- info: 'FormalProof4FHE.HasteBoots.HayateMapping.Main.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMapping.Main.read

/-- info: 'FormalProof4FHE.HasteBoots.HayateMapping.Switch.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMapping.Switch.read

/-- info: 'FormalProof4FHE.HasteBoots.HayateAffine.const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAffine.const

/-- info: 'FormalProof4FHE.HasteBoots.HayateAffine.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAffine.read

/-- info: 'FormalProof4FHE.HasteBoots.HayateAffine.fromCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAffine.fromCode

/-- info: 'FormalProof4FHE.HasteBoots.HayateAffine.substitute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAffine.substitute

/-- info: 'FormalProof4FHE.HasteBoots.HayateAffine.table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAffine.table

/-- info: 'FormalProof4FHE.HasteBoots.HayateAffine.basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAffine.basis

/-- info: 'FormalProof4FHE.HasteBoots.HayateAffine.eval_transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAffine.eval_transform

/-- info: 'FormalProof4FHE.HasteBoots.HayateAffine.zero.atRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAffine.zero.atRow

/-- info: 'FormalProof4FHE.HasteBoots.HayateAffine.product.atRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAffine.product.atRow

/-- info: 'FormalProof4FHE.HasteBoots.HayateAffine.sum.atRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAffine.sum.atRow

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyMap.join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyMap.join

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyMap.registered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyMap.registered

/-- info: 'FormalProof4FHE.HasteBoots.HayateMainMap.digit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMainMap.digit

/-- info: 'FormalProof4FHE.HasteBoots.HayateMainMap.joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMainMap.joined

/-- info: 'FormalProof4FHE.HasteBoots.HayateMainMap.absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMainMap.absent

/-- info: 'FormalProof4FHE.HasteBoots.HayateMainMap.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMainMap.main

/-- info: 'FormalProof4FHE.HasteBoots.HayateMainMap.padding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMainMap.padding

/-- info: 'FormalProof4FHE.HasteBoots.HayateRotationMap.prefixValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRotationMap.prefixValue

/-- info: 'FormalProof4FHE.HasteBoots.HayateRotationMap.endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRotationMap.endpoint

/-- info: 'FormalProof4FHE.HasteBoots.HayateRotationMap.prefixNTT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRotationMap.prefixNTT

/-- info: 'FormalProof4FHE.HasteBoots.HayateRotationMap.deltaNTT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRotationMap.deltaNTT

/-- info: 'FormalProof4FHE.HasteBoots.HayateRotationMap.fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRotationMap.fused

/-- info: 'FormalProof4FHE.HasteBoots.HayateRotationMap.prefixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRotationMap.prefixed

/-- info: 'FormalProof4FHE.HasteBoots.HayateCertified.Certificate.registered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCertified.Certificate.registered

/-- info: 'FormalProof4FHE.HasteBoots.HayateCertified.Certificate.refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCertified.Certificate.refines

/-- info: 'FormalProof4FHE.HasteBoots.HayateCertified.refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCertified.refines

/-- info: 'FormalProof4FHE.HasteBoots.HayateCertified.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCertified.sound

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublic.fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublic.fused

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublic.prefixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublic.prefixed

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublic.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublic.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublic.single16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublic.single16

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublic.single17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublic.single17

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublic.singleKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublic.singleKey

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublic.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublic.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublic.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublic.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublic.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublic.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublic.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublic.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateKnowledge.witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKnowledge.witness

/-- info: 'FormalProof4FHE.HasteBoots.HayateKnowledge.faithful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKnowledge.faithful

/-- info: 'FormalProof4FHE.HasteBoots.HayateKnowledge.alphabet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKnowledge.alphabet

/-- info: 'FormalProof4FHE.HasteBoots.HayateKnowledge.enough' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKnowledge.enough

/-- info: 'FormalProof4FHE.HasteBoots.HayateKnowledge.append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKnowledge.append

/-- info: 'FormalProof4FHE.HasteBoots.HayateKnowledge.Verifier.rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKnowledge.Verifier.rate

/-- info: 'FormalProof4FHE.HasteBoots.HayateKnowledge.Verifier.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKnowledge.Verifier.initial

/-- info: 'FormalProof4FHE.HasteBoots.HayateKnowledge.Verifier.prover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKnowledge.Verifier.prover

/-- info: 'FormalProof4FHE.HasteBoots.HayateKnowledge.Verifier.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKnowledge.Verifier.terminal

/-- info: 'FormalProof4FHE.HasteBoots.HayateKnowledge.Verifier.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKnowledge.Verifier.cover

/-- info: 'FormalProof4FHE.HasteBoots.HayateKnowledge.Verifier.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKnowledge.Verifier.step

/-- info: 'FormalProof4FHE.HasteBoots.HayateKnowledge.Verifier.rrbr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKnowledge.Verifier.rrbr

/-- info: 'FormalProof4FHE.HasteBoots.HayateInteraction.Game.relevant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateInteraction.Game.relevant

/-- info: 'FormalProof4FHE.HasteBoots.HayateInteraction.Game.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateInteraction.Game.run

/-- info: 'FormalProof4FHE.HasteBoots.HayateInteraction.Game.safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateInteraction.Game.safe

/-- info: 'FormalProof4FHE.HasteBoots.HayateInteraction.Game.soundPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateInteraction.Game.soundPath

/-- info: 'FormalProof4FHE.HasteBoots.HayateInteraction.Game.rrbr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateInteraction.Game.rrbr

/-- info: 'FormalProof4FHE.HasteBoots.HayateInteractive.recovers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateInteractive.recovers

/-- info: 'FormalProof4FHE.HasteBoots.HayateInteractive.rrbr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateInteractive.rrbr

/-- info: 'FormalProof4FHE.HasteBoots.HayateInteractive.rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateInteractive.rounds

/-- info: 'FormalProof4FHE.HasteBoots.HayateCompiler.estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCompiler.estimate

/-- info: 'FormalProof4FHE.HasteBoots.HayateCompiler.pq128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCompiler.pq128

/-- info: 'FormalProof4FHE.HasteBoots.HayateCompiler.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCompiler.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateCompiler.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCompiler.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateCompiler.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCompiler.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateCompiler.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCompiler.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateGuide.mapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGuide.mapped

/-- info: 'FormalProof4FHE.HasteBoots.HayateGuide.earlier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGuide.earlier

/-- info: 'FormalProof4FHE.HasteBoots.HayateGuide.later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGuide.later

/-- info: 'FormalProof4FHE.HasteBoots.HayateGuide.Guide.determined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGuide.Guide.determined

/-- info: 'FormalProof4FHE.HasteBoots.HayateGuide.Guide.bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGuide.Guide.bind

/-- info: 'FormalProof4FHE.HasteBoots.HayateGuide.Guide.sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGuide.Guide.sequence

/-- info: 'FormalProof4FHE.HasteBoots.HayateBatchPrefix.state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBatchPrefix.state

/-- info: 'FormalProof4FHE.HasteBoots.HayateBatchPrefix.marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBatchPrefix.marked

/-- info: 'FormalProof4FHE.HasteBoots.HayateBatchPrefix.risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBatchPrefix.risk

/-- info: 'FormalProof4FHE.HasteBoots.HayateBatchPrefix.current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBatchPrefix.current

/-- info: 'FormalProof4FHE.HasteBoots.HayateBatchPrefix.known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBatchPrefix.known

/-- info: 'FormalProof4FHE.HasteBoots.HayateBatchPrefix.guide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBatchPrefix.guide

/-- info: 'FormalProof4FHE.HasteBoots.HayateWhirPrefix.sumcheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWhirPrefix.sumcheck

/-- info: 'FormalProof4FHE.HasteBoots.HayateWhirPrefix.fold_now' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWhirPrefix.fold_now

/-- info: 'FormalProof4FHE.HasteBoots.HayateWhirPrefix.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWhirPrefix.read

/-- info: 'FormalProof4FHE.HasteBoots.HayateWhirPrefix.guide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWhirPrefix.guide

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedPrefix.packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedPrefix.packed

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedPrefix.at_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedPrefix.at_start

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedPrefix.at_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedPrefix.at_first

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedPrefix.at_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedPrefix.at_rest

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedPrefix.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedPrefix.zero

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedPrefix.guide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedPrefix.guide

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedPrefix.shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedPrefix.shared

/-- info: 'FormalProof4FHE.HasteBoots.HayateCubicPrefix.cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCubicPrefix.cubic

/-- info: 'FormalProof4FHE.HasteBoots.HayateCubicPrefix.suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCubicPrefix.suffix

/-- info: 'FormalProof4FHE.HasteBoots.HayateCubicPrefix.layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCubicPrefix.layer

/-- info: 'FormalProof4FHE.HasteBoots.HayateGkrPrefix.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGkrPrefix.split

/-- info: 'FormalProof4FHE.HasteBoots.HayateGkrPrefix.tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGkrPrefix.tree

/-- info: 'FormalProof4FHE.HasteBoots.HayateGkrPrefix.guide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGkrPrefix.guide

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningPrefix.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningPrefix.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningPrefix.rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningPrefix.rotation

/-- info: 'FormalProof4FHE.HasteBoots.HayateStagePrefix.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStagePrefix.main

/-- info: 'FormalProof4FHE.HasteBoots.HayateStagePrefix.key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStagePrefix.key

/-- info: 'FormalProof4FHE.HasteBoots.HayatePresentation.View.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePresentation.View.fixed

/-- info: 'FormalProof4FHE.HasteBoots.HayatePresentation.View.represented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePresentation.View.represented

/-- info: 'FormalProof4FHE.HasteBoots.HayatePresentation.View.bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePresentation.View.bind

/-- info: 'FormalProof4FHE.HasteBoots.HayateRolePrefix.linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRolePrefix.linked

/-- info: 'FormalProof4FHE.HasteBoots.HayateComponentPrefix.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateComponentPrefix.pair

/-- info: 'FormalProof4FHE.HasteBoots.HayateComponentPrefix.product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateComponentPrefix.product

/-- info: 'FormalProof4FHE.HasteBoots.HayateComponentPrefix.fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateComponentPrefix.fused

/-- info: 'FormalProof4FHE.HasteBoots.HayateComponentPrefix.prefixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateComponentPrefix.prefixed

/-- info: 'FormalProof4FHE.HasteBoots.HayateNativePrefix.first16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNativePrefix.first16

/-- info: 'FormalProof4FHE.HasteBoots.HayateNativePrefix.first17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNativePrefix.first17

/-- info: 'FormalProof4FHE.HasteBoots.HayateNativePrefix.firstKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNativePrefix.firstKey

/-- info: 'FormalProof4FHE.HasteBoots.HayateNativePrefix.last16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNativePrefix.last16

/-- info: 'FormalProof4FHE.HasteBoots.HayateNativePrefix.last17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNativePrefix.last17

/-- info: 'FormalProof4FHE.HasteBoots.HayateNativePrefix.lastKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNativePrefix.lastKey

/-- info: 'FormalProof4FHE.HasteBoots.HayateVisible.main16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVisible.main16

/-- info: 'FormalProof4FHE.HasteBoots.HayateVisible.main17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVisible.main17

/-- info: 'FormalProof4FHE.HasteBoots.HayateVisible.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVisible.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayateVisible.single16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVisible.single16

/-- info: 'FormalProof4FHE.HasteBoots.HayateVisible.single17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVisible.single17

/-- info: 'FormalProof4FHE.HasteBoots.HayateVisible.singleKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVisible.singleKey

/-- info: 'FormalProof4FHE.HasteBoots.HayateAnnounce.prior' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAnnounce.prior

/-- info: 'FormalProof4FHE.HasteBoots.HayateAnnounce.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAnnounce.fixed

/-- info: 'FormalProof4FHE.HasteBoots.HayateAnnounce.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAnnounce.bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateAnnounce.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAnnounce.complete

/-- info: 'FormalProof4FHE.HasteBoots.HayateAnnounce.pq128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAnnounce.pq128

/-- info: 'FormalProof4FHE.HasteBoots.HayateTyped.pq128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTyped.pq128

/-- info: 'FormalProof4FHE.HasteBoots.HayateTyped.of_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTyped.of_complete

/-- info: 'FormalProof4FHE.HasteBoots.HayateTyped.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTyped.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateTyped.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTyped.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateTyped.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTyped.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateTyped.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTyped.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateDecoding.narrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDecoding.narrow

/-- info: 'FormalProof4FHE.HasteBoots.HayateDecoding.determined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDecoding.determined

/-- info: 'FormalProof4FHE.HasteBoots.HayateDecoding.Submission.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDecoding.Submission.covered

/-- info: 'FormalProof4FHE.HasteBoots.HayateDecoding.Submission.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDecoding.Submission.complete

/-- info: 'FormalProof4FHE.HasteBoots.HayateBound.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBound.sound

/-- info: 'FormalProof4FHE.HasteBoots.HayateBound.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBound.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateBound.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBound.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateBound.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBound.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateBound.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBound.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateTransitions.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTransitions.uniform

/-- info: 'FormalProof4FHE.HasteBoots.HayateTransitions.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTransitions.bounded

/-- info: 'FormalProof4FHE.HasteBoots.HayateTransitions.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTransitions.initial

/-- info: 'FormalProof4FHE.HasteBoots.HayateTransitions.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTransitions.terminal

/-- info: 'FormalProof4FHE.HasteBoots.HayateTransitions.escape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTransitions.escape

/-- info: 'FormalProof4FHE.HasteBoots.HayateTransitions.extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTransitions.extraction

/-- info: 'FormalProof4FHE.HasteBoots.HayateTransitions.extensional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTransitions.extensional

/-- info: 'FormalProof4FHE.HasteBoots.HayateTransitions.games' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTransitions.games

/-- info: 'FormalProof4FHE.HasteBoots.HayateAdaptive.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAdaptive.next

/-- info: 'FormalProof4FHE.HasteBoots.HayateAdaptive.remaining' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAdaptive.remaining

/-- info: 'FormalProof4FHE.HasteBoots.HayateAdaptive.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAdaptive.start

/-- info: 'FormalProof4FHE.HasteBoots.HayateAdaptive.adaptive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAdaptive.adaptive

/-- info: 'FormalProof4FHE.HasteBoots.HayateAdaptive.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAdaptive.total

/-- info: 'FormalProof4FHE.HasteBoots.HayateEvaluator.tabulate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateEvaluator.tabulate_eq

/-- info: 'FormalProof4FHE.HasteBoots.HayateEvaluator.store_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateEvaluator.store_eq

/-- info: 'FormalProof4FHE.HasteBoots.HayateEvaluator.convolution_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateEvaluator.convolution_eq

/-- info: 'FormalProof4FHE.HasteBoots.HayateEvaluator.external_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateEvaluator.external_eq

/-- info: 'FormalProof4FHE.HasteBoots.HayateEvaluator.record_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateEvaluator.record_eq

/-- info: 'FormalProof4FHE.HasteBoots.HayateEvaluator.blind_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateEvaluator.blind_eq

/-- info: 'FormalProof4FHE.HasteBoots.HayateEvaluator.switch_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateEvaluator.switch_eq

/-- info: 'FormalProof4FHE.HasteBoots.HayateEvaluator.trace_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateEvaluator.trace_eq

/-- info: 'FormalProof4FHE.HasteBoots.HayateEvaluator.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateEvaluator.valid

/-- info: 'FormalProof4FHE.HasteBoots.HayateExtractor.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExtractor.same

/-- info: 'FormalProof4FHE.HasteBoots.HayateExtractor.identify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExtractor.identify

/-- info: 'FormalProof4FHE.HasteBoots.HayateExtractor.backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExtractor.backward

/-- info: 'FormalProof4FHE.HasteBoots.HayateExtractor.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExtractor.complete

/-- info: 'FormalProof4FHE.HasteBoots.HayateExtractor.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExtractor.sound

/-- info: 'FormalProof4FHE.HasteBoots.HayateExtractor.issued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExtractor.issued

/-- info: 'FormalProof4FHE.HasteBoots.HayateExtractor.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExtractor.unique

/-- info: 'FormalProof4FHE.HasteBoots.HayateExtractor.success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExtractor.success_iff

/-- info: 'FormalProof4FHE.HasteBoots.HayateExtractor.failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExtractor.failure

/-- info: 'FormalProof4FHE.HasteBoots.HayateExtractor.iff_issued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExtractor.iff_issued

/-- info: 'FormalProof4FHE.HasteBoots.HayateExtractor.interactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExtractor.interactive

/-- info: 'FormalProof4FHE.HasteBoots.HayateExtractor.quantum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExtractor.quantum

/-- info: 'FormalProof4FHE.HasteBoots.HayateAnnotations.estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAnnotations.estimate

/-- info: 'FormalProof4FHE.HasteBoots.HayateAnnotations.erase_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAnnotations.erase_write

/-- info: 'FormalProof4FHE.HasteBoots.HayateAnnotations.answers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAnnotations.answers

/-- info: 'FormalProof4FHE.HasteBoots.HayateAnnotations.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAnnotations.complete

/-- info: 'FormalProof4FHE.HasteBoots.HayateAnnotations.annotates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAnnotations.annotates

/-- info: 'FormalProof4FHE.HasteBoots.HayateAnnotations.iff_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAnnotations.iff_erase

/-- info: 'FormalProof4FHE.HasteBoots.HayateRepresentable.taken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRepresentable.taken

/-- info: 'FormalProof4FHE.HasteBoots.HayateRepresentable.serial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRepresentable.serial

/-- info: 'FormalProof4FHE.HasteBoots.HayateRepresentable.mapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRepresentable.mapped

/-- info: 'FormalProof4FHE.HasteBoots.HayateRepresentable.direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRepresentable.direct

/-- info: 'FormalProof4FHE.HasteBoots.HayateRepresentable.represented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRepresentable.represented

/-- info: 'FormalProof4FHE.HasteBoots.HayateRepresentable.bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRepresentable.bind

/-- info: 'FormalProof4FHE.HasteBoots.HayateRepresentable.on_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRepresentable.on_history

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackets.linked_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackets.linked_covers

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackets.annotatable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackets.annotatable

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackets.accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackets.accepts

/-- info: 'FormalProof4FHE.HasteBoots.HayateAttached.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAttached.pair

/-- info: 'FormalProof4FHE.HasteBoots.HayateAttached.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAttached.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateAttached.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAttached.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateAttached.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAttached.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateAttached.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAttached.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateLeaves.coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLeaves.coordinates

/-- info: 'FormalProof4FHE.HasteBoots.HayateLeaves.element_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLeaves.element_inj

/-- info: 'FormalProof4FHE.HasteBoots.HayateLeaves.element_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLeaves.element_length

/-- info: 'FormalProof4FHE.HasteBoots.HayateLeaves.extension_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLeaves.extension_length

/-- info: 'FormalProof4FHE.HasteBoots.HayateLeaves.column_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLeaves.column_length

/-- info: 'FormalProof4FHE.HasteBoots.HayateLeaves.switching_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLeaves.switching_length

/-- info: 'FormalProof4FHE.HasteBoots.HayateLeaves.Tree.binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLeaves.Tree.binding

/-- info: 'FormalProof4FHE.HasteBoots.HayateLeaves.Tree.target_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLeaves.Tree.target_limit

/-- info: 'FormalProof4FHE.HasteBoots.HayateLeaves.payload_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLeaves.payload_eq

/-- info: 'FormalProof4FHE.HasteBoots.HayateBlocks.reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBlocks.reading

/-- info: 'FormalProof4FHE.HasteBoots.HayateBlocks.singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBlocks.singleton

/-- info: 'FormalProof4FHE.HasteBoots.HayateBlocks.overBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBlocks.overBase

/-- info: 'FormalProof4FHE.HasteBoots.HayateFetch.positions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFetch.positions

/-- info: 'FormalProof4FHE.HasteBoots.HayateFetch.nat_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFetch.nat_rank

/-- info: 'FormalProof4FHE.HasteBoots.HayateFetch.at_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFetch.at_rank

/-- info: 'FormalProof4FHE.HasteBoots.HayateFetch.member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFetch.member

/-- info: 'FormalProof4FHE.HasteBoots.HayateFetch.address' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFetch.address

/-- info: 'FormalProof4FHE.HasteBoots.HayateFetch.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFetch.read

/-- info: 'FormalProof4FHE.HasteBoots.HayateFetch.fetch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFetch.fetch

/-- info: 'FormalProof4FHE.HasteBoots.HayateFetch.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFetch.ordered

/-- info: 'FormalProof4FHE.HasteBoots.HayateFetch.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFetch.next

/-- info: 'FormalProof4FHE.HasteBoots.HayateFetch.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFetch.last

/-- info: 'FormalProof4FHE.HasteBoots.HayateFetch.comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFetch.comparison

/-- info: 'FormalProof4FHE.HasteBoots.HayateMultiproof.Opening.equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMultiproof.Opening.equivalence

/-- info: 'FormalProof4FHE.HasteBoots.HayateRoots.injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRoots.injective

/-- info: 'FormalProof4FHE.HasteBoots.HayateRoots.limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRoots.limit

/-- info: 'FormalProof4FHE.HasteBoots.HayateRoots.top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRoots.top

/-- info: 'FormalProof4FHE.HasteBoots.HayateRoots.inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRoots.inner

/-- info: 'FormalProof4FHE.HasteBoots.HayateRoots.identified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRoots.identified

/-- info: 'FormalProof4FHE.HasteBoots.HayateRoots.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRoots.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.HayateRoots.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRoots.stable

/-- info: 'FormalProof4FHE.HasteBoots.HayateRoots.grouped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRoots.grouped

/-- info: 'FormalProof4FHE.HasteBoots.HayateRoots.disjoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRoots.disjoint

/-- info: 'FormalProof4FHE.HasteBoots.HayateRoots.context' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRoots.context

/-- info: 'FormalProof4FHE.HasteBoots.HayateRoots.recovered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRoots.recovered

/-- info: 'FormalProof4FHE.HasteBoots.HayateTables.Layout.select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTables.Layout.select

/-- info: 'FormalProof4FHE.HasteBoots.HayateTables.Layout.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTables.Layout.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateTables.Layout.address' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTables.Layout.address

/-- info: 'FormalProof4FHE.HasteBoots.HayateTables.Layout.in_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTables.Layout.in_order

/-- info: 'FormalProof4FHE.HasteBoots.HayateTables.Layout.checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTables.Layout.checks

/-- info: 'FormalProof4FHE.HasteBoots.HayateTables.Layout.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTables.Layout.fixed

/-- info: 'FormalProof4FHE.HasteBoots.HayateTables.Layout.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTables.Layout.stable

/-- info: 'FormalProof4FHE.HasteBoots.HayateTables.Layout.origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTables.Layout.origin

/-- info: 'FormalProof4FHE.HasteBoots.HayateTables.Layout.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTables.Layout.read

/-- info: 'FormalProof4FHE.HasteBoots.HayateTables.Layout.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTables.Layout.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.HayateTables.Layout.allocation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTables.Layout.allocation

/-- info: 'FormalProof4FHE.HasteBoots.HayateTables.Layout.all_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTables.Layout.all_read

/-- info: 'FormalProof4FHE.HasteBoots.HayateTables.Layout.switch_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTables.Layout.switch_size

/-- info: 'FormalProof4FHE.HasteBoots.HayateTables.Layout.switch_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTables.Layout.switch_index

/-- info: 'FormalProof4FHE.HasteBoots.HayateInitial.Source.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateInitial.Source.stable

/-- info: 'FormalProof4FHE.HasteBoots.HayateInitial.Source.overBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateInitial.Source.overBase

/-- info: 'FormalProof4FHE.HasteBoots.HayateInitial.Source.Proof.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateInitial.Source.Proof.read

/-- info: 'FormalProof4FHE.HasteBoots.HayateInitial.Source.Proof.table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateInitial.Source.Proof.table

/-- info: 'FormalProof4FHE.HasteBoots.HayateSuffix.dimensions' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSuffix.dimensions

/-- info: 'FormalProof4FHE.HasteBoots.HayateSuffix.entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSuffix.entry

/-- info: 'FormalProof4FHE.HasteBoots.HayateSuffix.Main.loss_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSuffix.Main.loss_eq

/-- info: 'FormalProof4FHE.HasteBoots.HayateSuffix.Key.loss_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSuffix.Key.loss_eq

/-- info: 'FormalProof4FHE.HasteBoots.HayateVerification.Check.accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVerification.Check.accept

/-- info: 'FormalProof4FHE.HasteBoots.HayateVerification.Check.reject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVerification.Check.reject

/-- info: 'FormalProof4FHE.HasteBoots.HayateVerification.Check.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVerification.Check.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateAuthenticated.Main.present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAuthenticated.Main.present

/-- info: 'FormalProof4FHE.HasteBoots.HayateAuthenticated.Key.present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAuthenticated.Key.present

/-- info: 'FormalProof4FHE.HasteBoots.HayateAuthenticated.Main.overBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAuthenticated.Main.overBase

/-- info: 'FormalProof4FHE.HasteBoots.HayateAuthenticated.Key.overBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAuthenticated.Key.overBase

/-- info: 'FormalProof4FHE.HasteBoots.HayateAuthenticated.Main.loss_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAuthenticated.Main.loss_eq

/-- info: 'FormalProof4FHE.HasteBoots.HayateAuthenticated.Key.loss_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAuthenticated.Key.loss_eq

/-- info: 'FormalProof4FHE.HasteBoots.HayateAuthenticated.Main.equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAuthenticated.Main.equivalence

/-- info: 'FormalProof4FHE.HasteBoots.HayateAuthenticated.Key.equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAuthenticated.Key.equivalence

/-- info: 'FormalProof4FHE.HasteBoots.HayateCommitted.opened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCommitted.opened

/-- info: 'FormalProof4FHE.HasteBoots.HayateCommitted.linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCommitted.linked

/-- info: 'FormalProof4FHE.HasteBoots.HayateCommitted.stage_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCommitted.stage_ok

/-- info: 'FormalProof4FHE.HasteBoots.HayateCommitted.accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCommitted.accepts

/-- info: 'FormalProof4FHE.HasteBoots.HayateCommitted.refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCommitted.refines

/-- info: 'FormalProof4FHE.HasteBoots.HayateBinding.refinesBoth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBinding.refinesBoth

/-- info: 'FormalProof4FHE.HasteBoots.HayateBinding.guarantee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBinding.guarantee

/-- info: 'FormalProof4FHE.HasteBoots.HayateBinding.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBinding.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateBinding.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBinding.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateBinding.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBinding.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateBinding.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBinding.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateSnapshots.Batch.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSnapshots.Batch.bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateSnapshots.Batch.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSnapshots.Batch.sub

/-- info: 'FormalProof4FHE.HasteBoots.HayateSnapshots.extends_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSnapshots.extends_final

/-- info: 'FormalProof4FHE.HasteBoots.HayateSnapshots.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSnapshots.bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateSnapshots.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSnapshots.numeric

/-- info: 'FormalProof4FHE.HasteBoots.HayateSnapshots.protected_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSnapshots.protected_all

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeclarations.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeclarations.count

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeclarations.keyCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeclarations.keyCount

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeclarations.capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeclarations.capacity

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeclarations.depths' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeclarations.depths

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeclarations.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeclarations.recorded

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeclarations.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeclarations.first

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeclarations.rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeclarations.rest

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeclarations.main_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeclarations.main_safe

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeclarations.key_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeclarations.key_safe

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeclarations.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeclarations.uniform

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeclarations.heights' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeclarations.heights

/-- info: 'FormalProof4FHE.HasteBoots.HayateDatabase.atKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDatabase.atKey

/-- info: 'FormalProof4FHE.HasteBoots.HayateDatabase.entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDatabase.entry

/-- info: 'FormalProof4FHE.HasteBoots.HayateDatabase.free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDatabase.free

/-- info: 'FormalProof4FHE.HasteBoots.HayateDatabase.grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDatabase.grows

/-- info: 'FormalProof4FHE.HasteBoots.HayateDatabase.added' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDatabase.added

/-- info: 'FormalProof4FHE.HasteBoots.HayateDatabase.Probe.some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDatabase.Probe.some_iff

/-- info: 'FormalProof4FHE.HasteBoots.HayateDatabase.Probe.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDatabase.Probe.same

/-- info: 'FormalProof4FHE.HasteBoots.HayateDatabase.Probe.changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDatabase.Probe.changes

/-- info: 'FormalProof4FHE.HasteBoots.HayateDatabase.Probe.cardinality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDatabase.Probe.cardinality

/-- info: 'FormalProof4FHE.HasteBoots.HayateDatabase.Probe.instability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDatabase.Probe.instability

/-- info: 'FormalProof4FHE.HasteBoots.HayateDatabase.Probe.real_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDatabase.Probe.real_bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateDatabase.Probe.numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDatabase.Probe.numeric

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadout.limit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadout.limit

/-- info: 'FormalProof4FHE.HasteBoots.HayateCommutation.controlled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCommutation.controlled

/-- info: 'FormalProof4FHE.HasteBoots.HayateCommutation.purified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCommutation.purified

/-- info: 'FormalProof4FHE.HasteBoots.HayateOneOracle.project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOneOracle.project

/-- info: 'FormalProof4FHE.HasteBoots.HayateOneOracle.unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOneOracle.unique

/-- info: 'FormalProof4FHE.HasteBoots.HayateOneOracle.literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOneOracle.literal

/-- info: 'FormalProof4FHE.HasteBoots.HayateOneOracle.admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOneOracle.admissible

/-- info: 'FormalProof4FHE.HasteBoots.HayateOneOracle.atKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOneOracle.atKey

/-- info: 'FormalProof4FHE.HasteBoots.HayateOneOracle.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOneOracle.single

/-- info: 'FormalProof4FHE.HasteBoots.HayateOneOracle.joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOneOracle.joint

/-- info: 'FormalProof4FHE.HasteBoots.HayateRecording.com_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRecording.com_error

/-- info: 'FormalProof4FHE.HasteBoots.HayateRecording.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRecording.step

/-- info: 'FormalProof4FHE.HasteBoots.HayateRecording.commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRecording.commute

/-- info: 'FormalProof4FHE.HasteBoots.HayateRecording.record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRecording.record

/-- info: 'FormalProof4FHE.HasteBoots.HayateRecording.com_numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRecording.com_numeric

/-- info: 'FormalProof4FHE.HasteBoots.HayateRecording.one_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRecording.one_step

/-- info: 'FormalProof4FHE.HasteBoots.HayateRecording.online_numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRecording.online_numeric

/-- info: 'FormalProof4FHE.HasteBoots.HayateChain.stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChain.stored

/-- info: 'FormalProof4FHE.HasteBoots.HayateChain.found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChain.found

/-- info: 'FormalProof4FHE.HasteBoots.HayateChain.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChain.sound

/-- info: 'FormalProof4FHE.HasteBoots.HayateChain.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChain.complete

/-- info: 'FormalProof4FHE.HasteBoots.HayateChain.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChain.bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateChain.get_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChain.get_same

/-- info: 'FormalProof4FHE.HasteBoots.HayateChain.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChain.stable

/-- info: 'FormalProof4FHE.HasteBoots.HayatePathCheck.queries_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePathCheck.queries_le

/-- info: 'FormalProof4FHE.HasteBoots.HayatePathCheck.count' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePathCheck.count

/-- info: 'FormalProof4FHE.HasteBoots.HayatePathCheck.Format.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePathCheck.Format.length

/-- info: 'FormalProof4FHE.HasteBoots.HayatePathCheck.Format.exact_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePathCheck.Format.exact_check

/-- info: 'FormalProof4FHE.HasteBoots.HayateConditions.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConditions.selected

/-- info: 'FormalProof4FHE.HasteBoots.HayateConditions.binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConditions.binding

/-- info: 'FormalProof4FHE.HasteBoots.HayateConditions.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConditions.valid

/-- info: 'FormalProof4FHE.HasteBoots.HayateConditions.literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConditions.literal

/-- info: 'FormalProof4FHE.HasteBoots.HayateConditions.opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConditions.opens

/-- info: 'FormalProof4FHE.HasteBoots.HayateConditions.conditions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConditions.conditions

/-- info: 'FormalProof4FHE.HasteBoots.HayateConditions.q1_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConditions.q1_le

/-- info: 'FormalProof4FHE.HasteBoots.HayateConditions.q2_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConditions.q2_le

/-- info: 'FormalProof4FHE.HasteBoots.HayateVcErrors.rate_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVcErrors.rate_mono

/-- info: 'FormalProof4FHE.HasteBoots.HayateVcErrors.monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVcErrors.monotone

/-- info: 'FormalProof4FHE.HasteBoots.HayateVcErrors.on_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVcErrors.on_le

/-- info: 'FormalProof4FHE.HasteBoots.HayateVcErrors.amplitudes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVcErrors.amplitudes

/-- info: 'FormalProof4FHE.HasteBoots.HayateVcErrors.extract_numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVcErrors.extract_numeric

/-- info: 'FormalProof4FHE.HasteBoots.HayateVcErrors.offline_numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVcErrors.offline_numeric

/-- info: 'FormalProof4FHE.HasteBoots.HayateVcErrors.on_numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVcErrors.on_numeric

/-- info: 'FormalProof4FHE.HasteBoots.HayateVcSecurity.instability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVcSecurity.instability

/-- info: 'FormalProof4FHE.HasteBoots.HayateVcSecurity.bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVcSecurity.bad

/-- info: 'FormalProof4FHE.HasteBoots.HayateVcSecurity.offline_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVcSecurity.offline_le

/-- info: 'FormalProof4FHE.HasteBoots.HayateVcSecurity.security' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVcSecurity.security

/-- info: 'FormalProof4FHE.HasteBoots.HayateVcPrice.cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVcPrice.cost

/-- info: 'FormalProof4FHE.HasteBoots.HayateVcPrice.pq128_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVcPrice.pq128_sup

/-- info: 'FormalProof4FHE.HasteBoots.HayateVcPrice.estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVcPrice.estimate

/-- info: 'FormalProof4FHE.HasteBoots.HayateExpansion.leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExpansion.leaf

/-- info: 'FormalProof4FHE.HasteBoots.HayateExpansion.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExpansion.branch

/-- info: 'FormalProof4FHE.HasteBoots.HayateExpansion.decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExpansion.decode

/-- info: 'FormalProof4FHE.HasteBoots.HayateExpansion.expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExpansion.expand

/-- info: 'FormalProof4FHE.HasteBoots.HayateExpansion.exact_route' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExpansion.exact_route

/-- info: 'FormalProof4FHE.HasteBoots.HayateCompact.climb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCompact.climb

/-- info: 'FormalProof4FHE.HasteBoots.HayateCompact.routes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCompact.routes

/-- info: 'FormalProof4FHE.HasteBoots.HayateCompact.log_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCompact.log_iff

/-- info: 'FormalProof4FHE.HasteBoots.HayateCompact.expanded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCompact.expanded

/-- info: 'FormalProof4FHE.HasteBoots.HayateCompact.checker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCompact.checker

/-- info: 'FormalProof4FHE.HasteBoots.HayateCompact.recovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCompact.recovered

/-- info: 'FormalProof4FHE.HasteBoots.HayateDomain.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDomain.finite

/-- info: 'FormalProof4FHE.HasteBoots.HayateDomain.Placement.leaf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDomain.Placement.leaf

/-- info: 'FormalProof4FHE.HasteBoots.HayateDomain.Placement.branch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDomain.Placement.branch

/-- info: 'FormalProof4FHE.HasteBoots.HayateMaterialize.direction' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMaterialize.direction

/-- info: 'FormalProof4FHE.HasteBoots.HayateMaterialize.down' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMaterialize.down

/-- info: 'FormalProof4FHE.HasteBoots.HayateMaterialize.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMaterialize.valid

/-- info: 'FormalProof4FHE.HasteBoots.HayateMaterialize.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMaterialize.fixed

/-- info: 'FormalProof4FHE.HasteBoots.HayateMaterialize.cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMaterialize.cost

/-- info: 'FormalProof4FHE.HasteBoots.HayateHonest.calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHonest.calls

/-- info: 'FormalProof4FHE.HasteBoots.HayateHonest.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHonest.result

/-- info: 'FormalProof4FHE.HasteBoots.HayateHonest.opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHonest.opens

/-- info: 'FormalProof4FHE.HasteBoots.HayateHonest.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHonest.complete

/-- info: 'FormalProof4FHE.HasteBoots.HayateHonest.all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHonest.all

/-- info: 'FormalProof4FHE.HasteBoots.HayateVcTree.secure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVcTree.secure

/-- info: 'FormalProof4FHE.HasteBoots.HayateVcTree.compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVcTree.compact

/-- info: 'FormalProof4FHE.HasteBoots.HayateVcTree.native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVcTree.native

/-- info: 'FormalProof4FHE.HasteBoots.HayateVcTree.concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVcTree.concrete

/-- info: 'FormalProof4FHE.HasteBoots.HayateVcTree.charges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateVcTree.charges

/-- info: 'FormalProof4FHE.HasteBoots.HayateWave.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWave.nonneg

/-- info: 'FormalProof4FHE.HasteBoots.HayateWave.pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWave.pos

/-- info: 'FormalProof4FHE.HasteBoots.HayateWave.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWave.square

/-- info: 'FormalProof4FHE.HasteBoots.HayateWave.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWave.zero

/-- info: 'FormalProof4FHE.HasteBoots.HayateWave.triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWave.triangle

/-- info: 'FormalProof4FHE.HasteBoots.HayateWave.minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWave.minus

/-- info: 'FormalProof4FHE.HasteBoots.HayateWave.op' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWave.op

/-- info: 'FormalProof4FHE.HasteBoots.HayateWave.shrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWave.shrink

/-- info: 'FormalProof4FHE.HasteBoots.HayateWave.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWave.sub

/-- info: 'FormalProof4FHE.HasteBoots.HayateWave.and' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWave.and

/-- info: 'FormalProof4FHE.HasteBoots.HayateWave.weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWave.weight

/-- info: 'FormalProof4FHE.HasteBoots.HayateWave.lighter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWave.lighter

/-- info: 'FormalProof4FHE.HasteBoots.HayateWave.projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWave.projection

/-- info: 'FormalProof4FHE.HasteBoots.HayateWave.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWave.mono

/-- info: 'FormalProof4FHE.HasteBoots.HayateWave.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWave.split

/-- info: 'FormalProof4FHE.HasteBoots.HayateWave.union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWave.union

/-- info: 'FormalProof4FHE.HasteBoots.HayateWave.choose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWave.choose

/-- info: 'FormalProof4FHE.HasteBoots.HayateWave.commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWave.commute

/-- info: 'FormalProof4FHE.HasteBoots.HayateAverage.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAverage.mono

/-- info: 'FormalProof4FHE.HasteBoots.HayateAverage.const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAverage.const

/-- info: 'FormalProof4FHE.HasteBoots.HayateAverage.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAverage.le

/-- info: 'FormalProof4FHE.HasteBoots.HayateAverage.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAverage.add

/-- info: 'FormalProof4FHE.HasteBoots.HayateAverage.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAverage.mul

/-- info: 'FormalProof4FHE.HasteBoots.HayateAverage.sum_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAverage.sum_mean

/-- info: 'FormalProof4FHE.HasteBoots.HayateAverage.comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAverage.comm

/-- info: 'FormalProof4FHE.HasteBoots.HayateAverage.permutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAverage.permutation

/-- info: 'FormalProof4FHE.HasteBoots.HayateAverage.pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAverage.pos

/-- info: 'FormalProof4FHE.HasteBoots.HayateAverage.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAverage.square

/-- info: 'FormalProof4FHE.HasteBoots.HayateAverage.expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAverage.expand

/-- info: 'FormalProof4FHE.HasteBoots.HayateAverage.larger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAverage.larger

/-- info: 'FormalProof4FHE.HasteBoots.HayateAverage.scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAverage.scale

/-- info: 'FormalProof4FHE.HasteBoots.HayateAverage.triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAverage.triangle

/-- info: 'FormalProof4FHE.HasteBoots.HayateAverage.from_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAverage.from_sq

/-- info: 'FormalProof4FHE.HasteBoots.HayateSelection.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSelection.point

/-- info: 'FormalProof4FHE.HasteBoots.HayateSelection.marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSelection.marked

/-- info: 'FormalProof4FHE.HasteBoots.HayateSelection.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSelection.total

/-- info: 'FormalProof4FHE.HasteBoots.HayateSelection.exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSelection.exchange

/-- info: 'FormalProof4FHE.HasteBoots.HayateLayer.Map.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLayer.Map.same

/-- info: 'FormalProof4FHE.HasteBoots.HayateLayer.Map.surround' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLayer.Map.surround

/-- info: 'FormalProof4FHE.HasteBoots.HayateLayer.Step.small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLayer.Step.small

/-- info: 'FormalProof4FHE.HasteBoots.HayateLayer.Step.change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLayer.Step.change

/-- info: 'FormalProof4FHE.HasteBoots.HayateLayer.Step.raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLayer.Step.raw

/-- info: 'FormalProof4FHE.HasteBoots.HayateLayer.Step.local_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLayer.Step.local_change

/-- info: 'FormalProof4FHE.HasteBoots.HayateLayer.Step.compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLayer.Step.compare

/-- info: 'FormalProof4FHE.HasteBoots.HayateLayer.Step.projected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLayer.Step.projected

/-- info: 'FormalProof4FHE.HasteBoots.HayateHybrid.Circuit.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHybrid.Circuit.size

/-- info: 'FormalProof4FHE.HasteBoots.HayateHybrid.Circuit.increments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHybrid.Circuit.increments

/-- info: 'FormalProof4FHE.HasteBoots.HayateHybrid.Circuit.distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHybrid.Circuit.distance

/-- info: 'FormalProof4FHE.HasteBoots.HayateHybrid.Circuit.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHybrid.Circuit.step

/-- info: 'FormalProof4FHE.HasteBoots.HayateHybrid.Circuit.comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHybrid.Circuit.comparison

/-- info: 'FormalProof4FHE.HasteBoots.HayateFinding.compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFinding.compare

/-- info: 'FormalProof4FHE.HasteBoots.HayateFinding.resampled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFinding.resampled

/-- info: 'FormalProof4FHE.HasteBoots.HayateFinding.partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFinding.partition

/-- info: 'FormalProof4FHE.HasteBoots.HayateFinding.redraw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFinding.redraw

/-- info: 'FormalProof4FHE.HasteBoots.HayateFinding.find' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFinding.find

/-- info: 'FormalProof4FHE.HasteBoots.HayateChallenge.preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChallenge.preserves

/-- info: 'FormalProof4FHE.HasteBoots.HayateChallenge.Box.compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChallenge.Box.compatible

/-- info: 'FormalProof4FHE.HasteBoots.HayateSide.perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSide.perm

/-- info: 'FormalProof4FHE.HasteBoots.HayateSide.small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSide.small

/-- info: 'FormalProof4FHE.HasteBoots.HayateSide.projects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSide.projects

/-- info: 'FormalProof4FHE.HasteBoots.HayateSide.drift_of_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSide.drift_of_norm

/-- info: 'FormalProof4FHE.HasteBoots.HayateSide.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSide.positive

/-- info: 'FormalProof4FHE.HasteBoots.HayateSide.drift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSide.drift

/-- info: 'FormalProof4FHE.HasteBoots.HayateSupport.slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSupport.slice

/-- info: 'FormalProof4FHE.HasteBoots.HayateSupport.external' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSupport.external

/-- info: 'FormalProof4FHE.HasteBoots.HayateSupport.sparse_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSupport.sparse_piece

/-- info: 'FormalProof4FHE.HasteBoots.HayateSupport.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSupport.next

/-- info: 'FormalProof4FHE.HasteBoots.HayateSupport.project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSupport.project

/-- info: 'FormalProof4FHE.HasteBoots.HayateSupport.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSupport.exact

/-- info: 'FormalProof4FHE.HasteBoots.HayatePurification.scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePurification.scale

/-- info: 'FormalProof4FHE.HasteBoots.HayatePurification.isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePurification.isometry

/-- info: 'FormalProof4FHE.HasteBoots.HayatePurification.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePurification.total

/-- info: 'FormalProof4FHE.HasteBoots.HayatePurification.row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePurification.row

/-- info: 'FormalProof4FHE.HasteBoots.HayatePurification.empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePurification.empty

/-- info: 'FormalProof4FHE.HasteBoots.HayatePurification.mass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePurification.mass_eq

/-- info: 'FormalProof4FHE.HasteBoots.HayatePurification.constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePurification.constant

/-- info: 'FormalProof4FHE.HasteBoots.HayatePurification.permutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePurification.permutation

/-- info: 'FormalProof4FHE.HasteBoots.HayatePurification.operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePurification.operator

/-- info: 'FormalProof4FHE.HasteBoots.HayateTableQuery.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTableQuery.block

/-- info: 'FormalProof4FHE.HasteBoots.HayateTableQuery.column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTableQuery.column

/-- info: 'FormalProof4FHE.HasteBoots.HayateTableQuery.query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTableQuery.query

/-- info: 'FormalProof4FHE.HasteBoots.HayateTwoOracles.Program.simulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTwoOracles.Program.simulation

/-- info: 'FormalProof4FHE.HasteBoots.HayateTwoOracles.Program.simulated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTwoOracles.Program.simulated

/-- info: 'FormalProof4FHE.HasteBoots.HayateTwoOracles.Program.unit_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTwoOracles.Program.unit_mass

/-- info: 'FormalProof4FHE.HasteBoots.HayateConsistency.actual' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConsistency.actual

/-- info: 'FormalProof4FHE.HasteBoots.HayateConsistency.projector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConsistency.projector

/-- info: 'FormalProof4FHE.HasteBoots.HayateConsistency.intertwine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConsistency.intertwine

/-- info: 'FormalProof4FHE.HasteBoots.HayateConsistency.true_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConsistency.true_mass

/-- info: 'FormalProof4FHE.HasteBoots.HayateConsistency.tolerable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConsistency.tolerable

/-- info: 'FormalProof4FHE.HasteBoots.HayateConsistency.estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConsistency.estimate

/-- info: 'FormalProof4FHE.HasteBoots.HayateConsistency.compared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConsistency.compared

/-- info: 'FormalProof4FHE.HasteBoots.HayateLogTransfer.entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLogTransfer.entry

/-- info: 'FormalProof4FHE.HasteBoots.HayateLogTransfer.columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLogTransfer.columns

/-- info: 'FormalProof4FHE.HasteBoots.HayateLogTransfer.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLogTransfer.mono

/-- info: 'FormalProof4FHE.HasteBoots.HayateLogTransfer.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLogTransfer.transfer

/-- info: 'FormalProof4FHE.HasteBoots.HayateMeasurement.compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMeasurement.compatible

/-- info: 'FormalProof4FHE.HasteBoots.HayateMeasurement.detects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMeasurement.detects

/-- info: 'FormalProof4FHE.HasteBoots.HayateMeasurement.bad_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMeasurement.bad_step

/-- info: 'FormalProof4FHE.HasteBoots.HayateMeasurement.bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMeasurement.bad

/-- info: 'FormalProof4FHE.HasteBoots.HayateMeasurement.collisions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMeasurement.collisions

/-- info: 'FormalProof4FHE.HasteBoots.HayateProbeFinding.Rule.on_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProbeFinding.Rule.on_free

/-- info: 'FormalProof4FHE.HasteBoots.HayateProbeFinding.Rule.rare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProbeFinding.Rule.rare

/-- info: 'FormalProof4FHE.HasteBoots.HayateProbeFinding.Rule.find' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProbeFinding.Rule.find

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryCosts.charge_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryCosts.charge_pos

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryCosts.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryCosts.one

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryCosts.per_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryCosts.per_role

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryCosts.increasing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryCosts.increasing

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryCosts.large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryCosts.large

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryCosts.usual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryCosts.usual

/-- info: 'FormalProof4FHE.HasteBoots.HayateExceptions.union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExceptions.union

/-- info: 'FormalProof4FHE.HasteBoots.HayateExceptions.any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExceptions.any

/-- info: 'FormalProof4FHE.HasteBoots.HayateExceptions.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExceptions.one

/-- info: 'FormalProof4FHE.HasteBoots.HayateExceptions.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExceptions.both

/-- info: 'FormalProof4FHE.HasteBoots.HayateRequests.Reader.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRequests.Reader.same

/-- info: 'FormalProof4FHE.HasteBoots.HayateRequests.Reader.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRequests.Reader.length

/-- info: 'FormalProof4FHE.HasteBoots.HayateRequests.Reader.runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRequests.Reader.runs

/-- info: 'FormalProof4FHE.HasteBoots.HayateRequests.Reader.uninterrupted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRequests.Reader.uninterrupted

/-- info: 'FormalProof4FHE.HasteBoots.HayateRequests.Reader.safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRequests.Reader.safe

/-- info: 'FormalProof4FHE.HasteBoots.HayateTerminal.readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTerminal.readout

/-- info: 'FormalProof4FHE.HasteBoots.HayateTerminal.base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTerminal.base

/-- info: 'FormalProof4FHE.HasteBoots.HayateTerminal.later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTerminal.later

/-- info: 'FormalProof4FHE.HasteBoots.HayateTerminal.rotation_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTerminal.rotation_safe

/-- info: 'FormalProof4FHE.HasteBoots.HayateTerminal.switching_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTerminal.switching_safe

/-- info: 'FormalProof4FHE.HasteBoots.HayateLogged.recovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLogged.recovered

/-- info: 'FormalProof4FHE.HasteBoots.HayateLogGame.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLogGame.covers

/-- info: 'FormalProof4FHE.HasteBoots.HayateLogGame.extracted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLogGame.extracted

/-- info: 'FormalProof4FHE.HasteBoots.HayateLogGame.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLogGame.sound

/-- info: 'FormalProof4FHE.HasteBoots.HayateTwoTables.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTwoTables.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateTwoTables.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTwoTables.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateTwoTables.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTwoTables.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateTwoTables.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTwoTables.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateRecheck.extends_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRecheck.extends_log

/-- info: 'FormalProof4FHE.HasteBoots.HayateRecheck.nodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRecheck.nodes

/-- info: 'FormalProof4FHE.HasteBoots.HayateRecheck.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRecheck.path

/-- info: 'FormalProof4FHE.HasteBoots.HayateRecheck.leaves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRecheck.leaves

/-- info: 'FormalProof4FHE.HasteBoots.HayateRecheck.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRecheck.verified

/-- info: 'FormalProof4FHE.HasteBoots.HayateRecheck.link' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRecheck.link

/-- info: 'FormalProof4FHE.HasteBoots.HayateRecheck.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRecheck.initial

/-- info: 'FormalProof4FHE.HasteBoots.HayateDraws.wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDraws.wide

/-- info: 'FormalProof4FHE.HasteBoots.HayateDraws.narrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDraws.narrow

/-- info: 'FormalProof4FHE.HasteBoots.HayateDraws.small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDraws.small

/-- info: 'FormalProof4FHE.HasteBoots.HayateDraws.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDraws.point

/-- info: 'FormalProof4FHE.HasteBoots.HayateDraws.sumcheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDraws.sumcheck

/-- info: 'FormalProof4FHE.HasteBoots.HayateDraws.folding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDraws.folding

/-- info: 'FormalProof4FHE.HasteBoots.HayateDraws.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDraws.read

/-- info: 'FormalProof4FHE.HasteBoots.HayateDraws.batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDraws.batch

/-- info: 'FormalProof4FHE.HasteBoots.HayateDraws.rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDraws.rows

/-- info: 'FormalProof4FHE.HasteBoots.HayateReplayPaths.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReplayPaths.equation

/-- info: 'FormalProof4FHE.HasteBoots.HayateReplayPaths.state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReplayPaths.state

/-- info: 'FormalProof4FHE.HasteBoots.HayateReplayPaths.recursive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReplayPaths.recursive

/-- info: 'FormalProof4FHE.HasteBoots.HayateReplayPaths.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReplayPaths.last

/-- info: 'FormalProof4FHE.HasteBoots.HayateReplayPaths.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReplayPaths.next

/-- info: 'FormalProof4FHE.HasteBoots.HayateReverify.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReverify.point

/-- info: 'FormalProof4FHE.HasteBoots.HayateReverify.wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReverify.wide

/-- info: 'FormalProof4FHE.HasteBoots.HayateReverify.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReverify.step

/-- info: 'FormalProof4FHE.HasteBoots.HayateReverify.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReverify.both

/-- info: 'FormalProof4FHE.HasteBoots.HayateReverify.opened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReverify.opened

/-- info: 'FormalProof4FHE.HasteBoots.HayateReverify.stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReverify.stage

/-- info: 'FormalProof4FHE.HasteBoots.HayateReopen.rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReopen.rotation

/-- info: 'FormalProof4FHE.HasteBoots.HayateReopen.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReopen.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayateReopen.main_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReopen.main_open

/-- info: 'FormalProof4FHE.HasteBoots.HayateReopen.key_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReopen.key_open

/-- info: 'FormalProof4FHE.HasteBoots.HayateReopen.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReopen.main

/-- info: 'FormalProof4FHE.HasteBoots.HayateReopen.key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReopen.key

/-- info: 'FormalProof4FHE.HasteBoots.HayateErasure.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateErasure.map

/-- info: 'FormalProof4FHE.HasteBoots.HayateErasure.bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateErasure.bind

/-- info: 'FormalProof4FHE.HasteBoots.HayateErasure.sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateErasure.sequence

/-- info: 'FormalProof4FHE.HasteBoots.HayateErasure.ask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateErasure.ask

/-- info: 'FormalProof4FHE.HasteBoots.HayateErasure.small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateErasure.small

/-- info: 'FormalProof4FHE.HasteBoots.HayateErasure.cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateErasure.cubic

/-- info: 'FormalProof4FHE.HasteBoots.HayateErasure.layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateErasure.layer

/-- info: 'FormalProof4FHE.HasteBoots.HayateErasure.tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateErasure.tree

/-- info: 'FormalProof4FHE.HasteBoots.HayateErasure.lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateErasure.lookup

/-- info: 'FormalProof4FHE.HasteBoots.HayateErasure.gkr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateErasure.gkr

/-- info: 'FormalProof4FHE.HasteBoots.HayateErasedComponents.atomic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateErasedComponents.atomic

/-- info: 'FormalProof4FHE.HasteBoots.HayateErasedComponents.packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateErasedComponents.packed

/-- info: 'FormalProof4FHE.HasteBoots.HayateErasedComponents.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateErasedComponents.zero

/-- info: 'FormalProof4FHE.HasteBoots.HayateErasedComponents.equality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateErasedComponents.equality

/-- info: 'FormalProof4FHE.HasteBoots.HayateErasedComponents.products' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateErasedComponents.products

/-- info: 'FormalProof4FHE.HasteBoots.HayateErasedComponents.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateErasedComponents.pair

/-- info: 'FormalProof4FHE.HasteBoots.HayateErasedComponents.array' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateErasedComponents.array

/-- info: 'FormalProof4FHE.HasteBoots.HayateRebase.lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRebase.lookup

/-- info: 'FormalProof4FHE.HasteBoots.HayateRebase.earlier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRebase.earlier

/-- info: 'FormalProof4FHE.HasteBoots.HayateRebase.move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRebase.move

/-- info: 'FormalProof4FHE.HasteBoots.HayateRebase.linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRebase.linked

/-- info: 'FormalProof4FHE.HasteBoots.HayateUpdates.fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateUpdates.fused

/-- info: 'FormalProof4FHE.HasteBoots.HayateUpdates.prefixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateUpdates.prefixed

/-- info: 'FormalProof4FHE.HasteBoots.HayateUpdates.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateUpdates.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayateUpdates.single16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateUpdates.single16

/-- info: 'FormalProof4FHE.HasteBoots.HayateUpdates.single17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateUpdates.single17

/-- info: 'FormalProof4FHE.HasteBoots.HayateUpdates.singleKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateUpdates.singleKey

/-- info: 'FormalProof4FHE.HasteBoots.HayateFrontCheck.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFrontCheck.step

/-- info: 'FormalProof4FHE.HasteBoots.HayateFrontCheck.stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFrontCheck.stage

/-- info: 'FormalProof4FHE.HasteBoots.HayateFrontCheck.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFrontCheck.next

/-- info: 'FormalProof4FHE.HasteBoots.HayateFrontCheck.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFrontCheck.main

/-- info: 'FormalProof4FHE.HasteBoots.HayateFrontCheck.key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFrontCheck.key

/-- info: 'FormalProof4FHE.HasteBoots.HayatePins.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePins.fixed

/-- info: 'FormalProof4FHE.HasteBoots.HayatePins.pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePins.pinned

/-- info: 'FormalProof4FHE.HasteBoots.HayateLabels.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLabels.step

/-- info: 'FormalProof4FHE.HasteBoots.HayateLabels.printer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLabels.printer

/-- info: 'FormalProof4FHE.HasteBoots.HayateFill.capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFill.capacity

/-- info: 'FormalProof4FHE.HasteBoots.HayateFill.primary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFill.primary

/-- info: 'FormalProof4FHE.HasteBoots.HayateFill.secondary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFill.secondary

/-- info: 'FormalProof4FHE.HasteBoots.HayateParcel.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParcel.main

/-- info: 'FormalProof4FHE.HasteBoots.HayateParcel.key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParcel.key

/-- info: 'FormalProof4FHE.HasteBoots.HayateParcel.Parcel.addresses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParcel.Parcel.addresses

/-- info: 'FormalProof4FHE.HasteBoots.HayateParcel.Parcel.located' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParcel.Parcel.located

/-- info: 'FormalProof4FHE.HasteBoots.HayateNamed.match_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNamed.match_at

/-- info: 'FormalProof4FHE.HasteBoots.HayateNamed.presented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNamed.presented

/-- info: 'FormalProof4FHE.HasteBoots.HayateNamed.admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNamed.admitted

/-- info: 'FormalProof4FHE.HasteBoots.HayateNamed.pulled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNamed.pulled

/-- info: 'FormalProof4FHE.HasteBoots.HayateSchemas.fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSchemas.fused

/-- info: 'FormalProof4FHE.HasteBoots.HayateSchemas.prefixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSchemas.prefixed

/-- info: 'FormalProof4FHE.HasteBoots.HayateSchemas.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSchemas.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayateSchemas.single16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSchemas.single16

/-- info: 'FormalProof4FHE.HasteBoots.HayateSchemas.single17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSchemas.single17

/-- info: 'FormalProof4FHE.HasteBoots.HayateSchemas.singleKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSchemas.singleKey

/-- info: 'FormalProof4FHE.HasteBoots.HayateOnce.clear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOnce.clear

/-- info: 'FormalProof4FHE.HasteBoots.HayateOnce.registered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOnce.registered

/-- info: 'FormalProof4FHE.HasteBoots.HayateOnce.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOnce.covers

/-- info: 'FormalProof4FHE.HasteBoots.HayateOnce.all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOnce.all

/-- info: 'FormalProof4FHE.HasteBoots.HayateOnce.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOnce.sound

/-- info: 'FormalProof4FHE.HasteBoots.HayateIntegrity.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateIntegrity.same

/-- info: 'FormalProof4FHE.HasteBoots.HayateIntegrity.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateIntegrity.sound

/-- info: 'FormalProof4FHE.HasteBoots.HayateIntegrity.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateIntegrity.split

/-- info: 'FormalProof4FHE.HasteBoots.HayateIntegrity.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateIntegrity.transfer

/-- info: 'FormalProof4FHE.HasteBoots.HayateIntegrity.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateIntegrity.budget

/-- info: 'FormalProof4FHE.HasteBoots.HayateIntegrity.pq128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateIntegrity.pq128

/-- info: 'FormalProof4FHE.HasteBoots.HayateIntegrity.wires' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateIntegrity.wires

/-- info: 'FormalProof4FHE.HasteBoots.HayateIntegrity.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateIntegrity.total

/-- info: 'FormalProof4FHE.HasteBoots.HayateIntegrity.wired_pq128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateIntegrity.wired_pq128

/-- info: 'FormalProof4FHE.HasteBoots.HayateGame.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGame.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateGame.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGame.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateGame.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGame.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateGame.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGame.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateFollow.Decoder.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFollow.Decoder.run

/-- info: 'FormalProof4FHE.HasteBoots.HayateFollow.Decoder.resolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFollow.Decoder.resolve

/-- info: 'FormalProof4FHE.HasteBoots.HayateFollow.Decoder.found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFollow.Decoder.found

/-- info: 'FormalProof4FHE.HasteBoots.HayateFollow.Decoder.unaffected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFollow.Decoder.unaffected

/-- info: 'FormalProof4FHE.HasteBoots.HayateFollow.Decoder.issued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFollow.Decoder.issued

/-- info: 'FormalProof4FHE.HasteBoots.HayateInstructions.literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateInstructions.literal

/-- info: 'FormalProof4FHE.HasteBoots.HayateInstructions.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateInstructions.decoded

/-- info: 'FormalProof4FHE.HasteBoots.HayateInstructions.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateInstructions.same

/-- info: 'FormalProof4FHE.HasteBoots.HayateAncestry.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAncestry.next

/-- info: 'FormalProof4FHE.HasteBoots.HayateAncestry.traverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAncestry.traverse

/-- info: 'FormalProof4FHE.HasteBoots.HayateAncestry.restored' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAncestry.restored

/-- info: 'FormalProof4FHE.HasteBoots.HayateAncestry.child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAncestry.child

/-- info: 'FormalProof4FHE.HasteBoots.HayateAncestry.parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAncestry.parent

/-- info: 'FormalProof4FHE.HasteBoots.HayateAncestry.fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAncestry.fork

/-- info: 'FormalProof4FHE.HasteBoots.HayateAncestry.bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAncestry.bytes

/-- info: 'FormalProof4FHE.HasteBoots.HayateAncestry.scalars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAncestry.scalars

/-- info: 'FormalProof4FHE.HasteBoots.HayateByteReader.skip_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateByteReader.skip_aux

/-- info: 'FormalProof4FHE.HasteBoots.HayateByteReader.address' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateByteReader.address

/-- info: 'FormalProof4FHE.HasteBoots.HayateByteReader.entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateByteReader.entry

/-- info: 'FormalProof4FHE.HasteBoots.HayateByteReader.previous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateByteReader.previous

/-- info: 'FormalProof4FHE.HasteBoots.HayateByteReader.Source.shortage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateByteReader.Source.shortage

/-- info: 'FormalProof4FHE.HasteBoots.HayateByteReader.Source.reciprocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateByteReader.Source.reciprocal

/-- info: 'FormalProof4FHE.HasteBoots.HayateWorkspace.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWorkspace.total

/-- info: 'FormalProof4FHE.HasteBoots.HayateWorkspace.norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWorkspace.norm

/-- info: 'FormalProof4FHE.HasteBoots.HayateWorkspace.event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWorkspace.event

/-- info: 'FormalProof4FHE.HasteBoots.HayateWorkspace.apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWorkspace.apply

/-- info: 'FormalProof4FHE.HasteBoots.HayateWorkspace.move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWorkspace.move

/-- info: 'FormalProof4FHE.HasteBoots.HayateWorkspace.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWorkspace.comp

/-- info: 'FormalProof4FHE.HasteBoots.HayateRandomTape.leading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRandomTape.leading

/-- info: 'FormalProof4FHE.HasteBoots.HayateRandomTape.difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRandomTape.difference

/-- info: 'FormalProof4FHE.HasteBoots.HayateRandomTape.combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRandomTape.combine

/-- info: 'FormalProof4FHE.HasteBoots.HayateRandomTape.reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRandomTape.reindex

/-- info: 'FormalProof4FHE.HasteBoots.HayateRandomTape.together' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRandomTape.together

/-- info: 'FormalProof4FHE.HasteBoots.HayateRandomTape.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRandomTape.uniform

/-- info: 'FormalProof4FHE.HasteBoots.HayateRandomTape.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRandomTape.bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateMixed.twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMixed.twice

/-- info: 'FormalProof4FHE.HasteBoots.HayateMixed.answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMixed.answer

/-- info: 'FormalProof4FHE.HasteBoots.HayateXof.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateXof.exact

/-- info: 'FormalProof4FHE.HasteBoots.HayateXof.measured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateXof.measured

/-- info: 'FormalProof4FHE.HasteBoots.HayateXof.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateXof.transfer

/-- info: 'FormalProof4FHE.HasteBoots.HayateJoint.project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateJoint.project

/-- info: 'FormalProof4FHE.HasteBoots.HayateJoint.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateJoint.same

/-- info: 'FormalProof4FHE.HasteBoots.HayateJoint.all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateJoint.all

/-- info: 'FormalProof4FHE.HasteBoots.HayateJoint.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateJoint.sound

/-- info: 'FormalProof4FHE.HasteBoots.HayateClean.total_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClean.total_at

/-- info: 'FormalProof4FHE.HasteBoots.HayateClean.operate_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClean.operate_at

/-- info: 'FormalProof4FHE.HasteBoots.HayateClean.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClean.total

/-- info: 'FormalProof4FHE.HasteBoots.HayateClean.operate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClean.operate

/-- info: 'FormalProof4FHE.HasteBoots.HayateClean.norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClean.norm

/-- info: 'FormalProof4FHE.HasteBoots.HayateClean.event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClean.event

/-- info: 'FormalProof4FHE.HasteBoots.HayateClean.move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClean.move

/-- info: 'FormalProof4FHE.HasteBoots.HayateClean.apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClean.apply

/-- info: 'FormalProof4FHE.HasteBoots.HayateXor.twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateXor.twice

/-- info: 'FormalProof4FHE.HasteBoots.HayateXor.query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateXor.query

/-- info: 'FormalProof4FHE.HasteBoots.HayateReversible.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReversible.first

/-- info: 'FormalProof4FHE.HasteBoots.HayateReversible.second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReversible.second

/-- info: 'FormalProof4FHE.HasteBoots.HayateReversible.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReversible.exact

/-- info: 'FormalProof4FHE.HasteBoots.HayateReversible.measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReversible.measure

/-- info: 'FormalProof4FHE.HasteBoots.HayateReversible.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReversible.mono

/-- info: 'FormalProof4FHE.HasteBoots.HayateReversible.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReversible.split

/-- info: 'FormalProof4FHE.HasteBoots.HayateCoherent.all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCoherent.all

/-- info: 'FormalProof4FHE.HasteBoots.HayateCoherent.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCoherent.sound

/-- info: 'FormalProof4FHE.HasteBoots.HayateOutcome.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOutcome.transfer

/-- info: 'FormalProof4FHE.HasteBoots.HayateOutcome.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOutcome.budget

/-- info: 'FormalProof4FHE.HasteBoots.HayateOutcome.pq128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOutcome.pq128

/-- info: 'FormalProof4FHE.HasteBoots.HayateOutcome.wires' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOutcome.wires

/-- info: 'FormalProof4FHE.HasteBoots.HayateOutcome.integrity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOutcome.integrity

/-- info: 'FormalProof4FHE.HasteBoots.HayateOutcome.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOutcome.total

/-- info: 'FormalProof4FHE.HasteBoots.HayateOutcome.wired_pq128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOutcome.wired_pq128

/-- info: 'FormalProof4FHE.HasteBoots.HayateDomains.snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDomains.snoc

/-- info: 'FormalProof4FHE.HasteBoots.HayateDomains.starts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDomains.starts

/-- info: 'FormalProof4FHE.HasteBoots.HayateDomains.added' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDomains.added

/-- info: 'FormalProof4FHE.HasteBoots.HayateDomains.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDomains.append

/-- info: 'FormalProof4FHE.HasteBoots.HayateDomains.bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDomains.bytes

/-- info: 'FormalProof4FHE.HasteBoots.HayateDomains.field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDomains.field

/-- info: 'FormalProof4FHE.HasteBoots.HayateDomains.checkpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDomains.checkpoint

/-- info: 'FormalProof4FHE.HasteBoots.HayateDomains.seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDomains.seed

/-- info: 'FormalProof4FHE.HasteBoots.HayateDomains.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDomains.finish

/-- info: 'FormalProof4FHE.HasteBoots.HayateDomains.receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDomains.receipt

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashInputs.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashInputs.initial

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashInputs.internal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashInputs.internal

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashInputs.binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashInputs.binding

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashInputs.switchingGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashInputs.switchingGroup

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashInputs.whirParameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashInputs.whirParameters

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashInputs.liftParameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashInputs.liftParameters

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashInputs.matrixParameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashInputs.matrixParameters

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashInputs.profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashInputs.profile

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashInputs.stacked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashInputs.stacked

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashInputs.slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashInputs.slot

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashInputs.slotIndex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashInputs.slotIndex

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashInputs.lifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashInputs.lifted

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashInputs.folded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashInputs.folded

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashInputs.plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashInputs.plain

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashInputs.key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashInputs.key

/-- info: 'FormalProof4FHE.HasteBoots.HayateByteDomain.disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateByteDomain.disjoint

/-- info: 'FormalProof4FHE.HasteBoots.HayateByteDomain.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateByteDomain.exact

/-- info: 'FormalProof4FHE.HasteBoots.HayateByteDomain.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateByteDomain.length

/-- info: 'FormalProof4FHE.HasteBoots.HayateByteDomain.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateByteDomain.covers

/-- info: 'FormalProof4FHE.HasteBoots.HayateByteDomain.on_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateByteDomain.on_left

/-- info: 'FormalProof4FHE.HasteBoots.HayateByteDomain.on_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateByteDomain.on_right

/-- info: 'FormalProof4FHE.HasteBoots.HayateByteDomain.populated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateByteDomain.populated

/-- info: 'FormalProof4FHE.HasteBoots.HayateLaw.average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLaw.average

/-- info: 'FormalProof4FHE.HasteBoots.HayateLaw.distinct' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLaw.distinct

/-- info: 'FormalProof4FHE.HasteBoots.HayateLaw.onto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLaw.onto

/-- info: 'FormalProof4FHE.HasteBoots.HayateLaw.whole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLaw.whole

/-- info: 'FormalProof4FHE.HasteBoots.HayateLaw.digest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLaw.digest

/-- info: 'FormalProof4FHE.HasteBoots.HayateLaw.slice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLaw.slice

/-- info: 'FormalProof4FHE.HasteBoots.HayateLaw.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLaw.uniform

/-- info: 'FormalProof4FHE.HasteBoots.HayateLaw.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLaw.exact

/-- info: 'FormalProof4FHE.HasteBoots.HayateCarry.equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCarry.equal

/-- info: 'FormalProof4FHE.HasteBoots.HayateCarry.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCarry.last

/-- info: 'FormalProof4FHE.HasteBoots.HayateCarry.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCarry.total

/-- info: 'FormalProof4FHE.HasteBoots.HayateCarry.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCarry.exact

/-- info: 'FormalProof4FHE.HasteBoots.HayatePost.moved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePost.moved

/-- info: 'FormalProof4FHE.HasteBoots.HayatePost.attached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePost.attached

/-- info: 'FormalProof4FHE.HasteBoots.HayatePost.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePost.last

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferred.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferred.recover

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferred.state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferred.state

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferred.joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferred.joint

/-- info: 'FormalProof4FHE.HasteBoots.HayateAfter.realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAfter.realizes

/-- info: 'FormalProof4FHE.HasteBoots.HayateAfter.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAfter.mono

/-- info: 'FormalProof4FHE.HasteBoots.HayateJournal.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateJournal.next

/-- info: 'FormalProof4FHE.HasteBoots.HayateJournal.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateJournal.same

/-- info: 'FormalProof4FHE.HasteBoots.HayateJournal.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateJournal.length

/-- info: 'FormalProof4FHE.HasteBoots.HayateJournal.consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateJournal.consistent

/-- info: 'FormalProof4FHE.HasteBoots.HayateJournal.logged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateJournal.logged

/-- info: 'FormalProof4FHE.HasteBoots.HayateJournal.available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateJournal.available

/-- info: 'FormalProof4FHE.HasteBoots.HayateJournal.cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateJournal.cap

/-- info: 'FormalProof4FHE.HasteBoots.HayateJournal.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateJournal.bounded

/-- info: 'FormalProof4FHE.HasteBoots.HayateJournal.untouched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateJournal.untouched

/-- info: 'FormalProof4FHE.HasteBoots.HayateJournal.unobserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateJournal.unobserved

/-- info: 'FormalProof4FHE.HasteBoots.HayateJournal.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateJournal.mono

/-- info: 'FormalProof4FHE.HasteBoots.HayateResult.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateResult.same

/-- info: 'FormalProof4FHE.HasteBoots.HayateResult.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateResult.sound

/-- info: 'FormalProof4FHE.HasteBoots.HayateResult.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateResult.error

/-- info: 'FormalProof4FHE.HasteBoots.HayateResult.extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateResult.extraction

/-- info: 'FormalProof4FHE.HasteBoots.HayateObserved.charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateObserved.charged

/-- info: 'FormalProof4FHE.HasteBoots.HayateObserved.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateObserved.sound

/-- info: 'FormalProof4FHE.HasteBoots.HayateByteCalls.equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateByteCalls.equal

/-- info: 'FormalProof4FHE.HasteBoots.HayateByteCalls.faithful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateByteCalls.faithful

/-- info: 'FormalProof4FHE.HasteBoots.HayateByteCalls.request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateByteCalls.request

/-- info: 'FormalProof4FHE.HasteBoots.HayateByteCalls.available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateByteCalls.available

/-- info: 'FormalProof4FHE.HasteBoots.HayateByteCalls.no_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateByteCalls.no_other

/-- info: 'FormalProof4FHE.HasteBoots.HayateMeasured.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMeasured.exact

/-- info: 'FormalProof4FHE.HasteBoots.HayateMeasured.unobserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMeasured.unobserved

/-- info: 'FormalProof4FHE.HasteBoots.HayateMeasured.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMeasured.split

/-- info: 'FormalProof4FHE.HasteBoots.HayateMeasured.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMeasured.mono

/-- info: 'FormalProof4FHE.HasteBoots.HayateMeasured.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMeasured.sound

/-- info: 'FormalProof4FHE.HasteBoots.HayateMeasured.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMeasured.error

/-- info: 'FormalProof4FHE.HasteBoots.HayateMeasured.extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMeasured.extraction

/-- info: 'FormalProof4FHE.HasteBoots.HayateIdeal.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateIdeal.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateIdeal.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateIdeal.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateIdeal.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateIdeal.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateIdeal.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateIdeal.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateExternal.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExternal.transfer

/-- info: 'FormalProof4FHE.HasteBoots.HayateExternal.pq128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExternal.pq128

/-- info: 'FormalProof4FHE.HasteBoots.HayateExternal.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExternal.exact

/-- info: 'FormalProof4FHE.HasteBoots.HayateExternal.recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExternal.recovery

/-- info: 'FormalProof4FHE.HasteBoots.HayateExternal.wires' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExternal.wires

/-- info: 'FormalProof4FHE.HasteBoots.HayateExternal.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExternal.total

/-- info: 'FormalProof4FHE.HasteBoots.HayateExternal.wired_pq128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExternal.wired_pq128

/-- info: 'FormalProof4FHE.HasteBoots.HayateHistory.snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHistory.snoc

/-- info: 'FormalProof4FHE.HasteBoots.HayateHistory.quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHistory.quiet

/-- info: 'FormalProof4FHE.HasteBoots.HayateHistory.drawn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHistory.drawn

/-- info: 'FormalProof4FHE.HasteBoots.HayateHistory.closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHistory.closed

/-- info: 'FormalProof4FHE.HasteBoots.HayateHistory.add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHistory.add

/-- info: 'FormalProof4FHE.HasteBoots.HayateHistory.record' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHistory.record

/-- info: 'FormalProof4FHE.HasteBoots.HayateHistory.mapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHistory.mapped

/-- info: 'FormalProof4FHE.HasteBoots.HayateHistory.restored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHistory.restored

/-- info: 'FormalProof4FHE.HasteBoots.HayateHistory.collected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHistory.collected

/-- info: 'FormalProof4FHE.HasteBoots.HayateHistory.parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHistory.parent

/-- info: 'FormalProof4FHE.HasteBoots.HayateHistory.child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHistory.child

/-- info: 'FormalProof4FHE.HasteBoots.HayateChronology.empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChronology.empty

/-- info: 'FormalProof4FHE.HasteBoots.HayateChronology.Seen.snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChronology.Seen.snoc

/-- info: 'FormalProof4FHE.HasteBoots.HayateChronology.Seen.distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChronology.Seen.distinct

/-- info: 'FormalProof4FHE.HasteBoots.HayateChronology.Seen.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChronology.Seen.split

/-- info: 'FormalProof4FHE.HasteBoots.HayateChronology.Segment.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChronology.Segment.unique

/-- info: 'FormalProof4FHE.HasteBoots.HayateChronology.Segment.keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChronology.Segment.keys

/-- info: 'FormalProof4FHE.HasteBoots.HayateChronology.Segment.tapes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChronology.Segment.tapes

/-- info: 'FormalProof4FHE.HasteBoots.HayateParent.decoded.of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParent.decoded.of

/-- info: 'FormalProof4FHE.HasteBoots.HayateParent.decoded.exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParent.decoded.exact

/-- info: 'FormalProof4FHE.HasteBoots.HayateParent.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParent.next

/-- info: 'FormalProof4FHE.HasteBoots.HayateParent.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParent.initial

/-- info: 'FormalProof4FHE.HasteBoots.HayateParent.header_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParent.header_kept

/-- info: 'FormalProof4FHE.HasteBoots.HayateParent.Parent.quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParent.Parent.quiet

/-- info: 'FormalProof4FHE.HasteBoots.HayateParent.Parent.draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParent.Parent.draw

/-- info: 'FormalProof4FHE.HasteBoots.HayateChild.header' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChild.header

/-- info: 'FormalProof4FHE.HasteBoots.HayateChild.fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChild.fork

/-- info: 'FormalProof4FHE.HasteBoots.HayateChild.Child.quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChild.Child.quiet

/-- info: 'FormalProof4FHE.HasteBoots.HayateChild.Child.draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChild.Child.draw

/-- info: 'FormalProof4FHE.HasteBoots.HayateChild.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChild.finish

/-- info: 'FormalProof4FHE.HasteBoots.HayateOperations.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOperations.start

/-- info: 'FormalProof4FHE.HasteBoots.HayateOperations.Track.seen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOperations.Track.seen

/-- info: 'FormalProof4FHE.HasteBoots.HayateOperations.Track.draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOperations.Track.draw

/-- info: 'FormalProof4FHE.HasteBoots.HayateOperations.Track.quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOperations.Track.quiet

/-- info: 'FormalProof4FHE.HasteBoots.HayateOperations.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOperations.append

/-- info: 'FormalProof4FHE.HasteBoots.HayateOperations.bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOperations.bytes

/-- info: 'FormalProof4FHE.HasteBoots.HayateOperations.field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOperations.field

/-- info: 'FormalProof4FHE.HasteBoots.HayateOperations.identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOperations.identity

/-- info: 'FormalProof4FHE.HasteBoots.HayateOperations.candidates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOperations.candidates

/-- info: 'FormalProof4FHE.HasteBoots.HayateOperations.received' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOperations.received

/-- info: 'FormalProof4FHE.HasteBoots.HayateOperations.fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOperations.fork

/-- info: 'FormalProof4FHE.HasteBoots.HayateOperations.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOperations.finish

/-- info: 'FormalProof4FHE.HasteBoots.HayateOperations.Track.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOperations.Track.ordered

/-- info: 'FormalProof4FHE.HasteBoots.HayateDerivation.Family.represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDerivation.Family.represents

/-- info: 'FormalProof4FHE.HasteBoots.HayateDerivation.Family.raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDerivation.Family.raw

/-- info: 'FormalProof4FHE.HasteBoots.HayateDerivation.Family.match_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDerivation.Family.match_at

/-- info: 'FormalProof4FHE.HasteBoots.HayateDerivation.Family.from_track' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDerivation.Family.from_track

/-- info: 'FormalProof4FHE.HasteBoots.HayateRoleHistory.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRoleHistory.agree

/-- info: 'FormalProof4FHE.HasteBoots.HayateRoleHistory.checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRoleHistory.checks

/-- info: 'FormalProof4FHE.HasteBoots.HayateRoleHistory.direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRoleHistory.direct

/-- info: 'FormalProof4FHE.HasteBoots.HayateRoleHistory.labels_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRoleHistory.labels_eq

/-- info: 'FormalProof4FHE.HasteBoots.HayateTranscriptCheck.included' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTranscriptCheck.included

/-- info: 'FormalProof4FHE.HasteBoots.HayateRefinement.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRefinement.covers

/-- info: 'FormalProof4FHE.HasteBoots.HayateRefinement.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRefinement.sound

/-- info: 'FormalProof4FHE.HasteBoots.HayateRefinement.verification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRefinement.verification

/-- info: 'FormalProof4FHE.HasteBoots.HayateRefinement.recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRefinement.recovery

/-- info: 'FormalProof4FHE.HasteBoots.HayateByteSecurity.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateByteSecurity.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateByteSecurity.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateByteSecurity.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateByteSecurity.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateByteSecurity.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateByteSecurity.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateByteSecurity.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateSplice.measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSplice.measurable

/-- info: 'FormalProof4FHE.HasteBoots.HayateSplice.coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSplice.coordinates

/-- info: 'FormalProof4FHE.HasteBoots.HayateSplice.preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSplice.preserves

/-- info: 'FormalProof4FHE.HasteBoots.HayateSplice.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSplice.split

/-- info: 'FormalProof4FHE.HasteBoots.HayateSplice.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSplice.bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateExtra.table_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExtra.table_eq

/-- info: 'FormalProof4FHE.HasteBoots.HayateExtra.extra_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExtra.extra_eq

/-- info: 'FormalProof4FHE.HasteBoots.HayateExtra.integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExtra.integrable

/-- info: 'FormalProof4FHE.HasteBoots.HayateExtra.average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExtra.average

/-- info: 'FormalProof4FHE.HasteBoots.HayateExtra.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExtra.bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateAdvice.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAdvice.point

/-- info: 'FormalProof4FHE.HasteBoots.HayateAdvice.tab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAdvice.tab

/-- info: 'FormalProof4FHE.HasteBoots.HayateAdvice.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAdvice.uniform

/-- info: 'FormalProof4FHE.HasteBoots.HayateAdvice.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAdvice.bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateLong.away' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLong.away

/-- info: 'FormalProof4FHE.HasteBoots.HayateLong.response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLong.response

/-- info: 'FormalProof4FHE.HasteBoots.HayateLong.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLong.exact

/-- info: 'FormalProof4FHE.HasteBoots.HayateLong.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLong.uniform

/-- info: 'FormalProof4FHE.HasteBoots.HayateLong.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLong.bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateCollector.width' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCollector.width

/-- info: 'FormalProof4FHE.HasteBoots.HayateCollector.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCollector.first

/-- info: 'FormalProof4FHE.HasteBoots.HayateCollector.rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCollector.rest

/-- info: 'FormalProof4FHE.HasteBoots.HayateCollector.leading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCollector.leading

/-- info: 'FormalProof4FHE.HasteBoots.HayateCollector.trailing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCollector.trailing

/-- info: 'FormalProof4FHE.HasteBoots.HayateCollector.collect_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCollector.collect_eq

/-- info: 'FormalProof4FHE.HasteBoots.HayateCollector.native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCollector.native

/-- info: 'FormalProof4FHE.HasteBoots.HayateCollector.exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCollector.exhausted

/-- info: 'FormalProof4FHE.HasteBoots.HayateFieldRequest.collected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFieldRequest.collected

/-- info: 'FormalProof4FHE.HasteBoots.HayateFieldRequest.conversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFieldRequest.conversion

/-- info: 'FormalProof4FHE.HasteBoots.HayateFieldRequest.suspended' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFieldRequest.suspended

/-- info: 'FormalProof4FHE.HasteBoots.HayateFieldRequest.completed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFieldRequest.completed

/-- info: 'FormalProof4FHE.HasteBoots.HayateFieldRequest.no_retry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFieldRequest.no_retry

/-- info: 'FormalProof4FHE.HasteBoots.HayateFieldRequest.consumed_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFieldRequest.consumed_le

/-- info: 'FormalProof4FHE.HasteBoots.HayateFieldRequest.consumed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFieldRequest.consumed

/-- info: 'FormalProof4FHE.HasteBoots.HayateFieldRequest.history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFieldRequest.history

/-- info: 'FormalProof4FHE.HasteBoots.HayateFieldRequest.scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFieldRequest.scalar

/-- info: 'FormalProof4FHE.HasteBoots.HayateXofReader.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateXofReader.fixed

/-- info: 'FormalProof4FHE.HasteBoots.HayateXofReader.tapes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateXofReader.tapes

/-- info: 'FormalProof4FHE.HasteBoots.HayateXofReader.outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateXofReader.outside

/-- info: 'FormalProof4FHE.HasteBoots.HayateXofReader.inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateXofReader.inside

/-- info: 'FormalProof4FHE.HasteBoots.HayateXofReader.reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateXofReader.reads

/-- info: 'FormalProof4FHE.HasteBoots.HayateXofReader.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateXofReader.same

/-- info: 'FormalProof4FHE.HasteBoots.HayateXofReader.ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateXofReader.ordinary

/-- info: 'FormalProof4FHE.HasteBoots.HayateXofReader.same_reader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateXofReader.same_reader

/-- info: 'FormalProof4FHE.HasteBoots.HayateXofReader.log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateXofReader.log

/-- info: 'FormalProof4FHE.HasteBoots.HayateXofReader.available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateXofReader.available

/-- info: 'FormalProof4FHE.HasteBoots.HayateXofReader.no_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateXofReader.no_other

/-- info: 'FormalProof4FHE.HasteBoots.HayateFiniteRead.measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFiniteRead.measurable

/-- info: 'FormalProof4FHE.HasteBoots.HayateFiniteRead.witnessed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFiniteRead.witnessed

/-- info: 'FormalProof4FHE.HasteBoots.HayateFiniteRead.integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFiniteRead.integrable

/-- info: 'FormalProof4FHE.HasteBoots.HayateFull.integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFull.integrable

/-- info: 'FormalProof4FHE.HasteBoots.HayateFull.fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFull.fix

/-- info: 'FormalProof4FHE.HasteBoots.HayateFull.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFull.bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateFull.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFull.transfer

/-- info: 'FormalProof4FHE.HasteBoots.HayateFullSecurity.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFullSecurity.fixed

/-- info: 'FormalProof4FHE.HasteBoots.HayateFullSecurity.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFullSecurity.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateFullSecurity.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFullSecurity.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateFullSecurity.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFullSecurity.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateFullSecurity.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFullSecurity.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateCalls.actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCalls.actual

/-- info: 'FormalProof4FHE.HasteBoots.HayateCalls.contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCalls.contains

/-- info: 'FormalProof4FHE.HasteBoots.HayateCalls.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCalls.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.HayateCalls.segments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCalls.segments

/-- info: 'FormalProof4FHE.HasteBoots.HayateFinitePath.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFinitePath.same

/-- info: 'FormalProof4FHE.HasteBoots.HayateFinitePath.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFinitePath.stable

/-- info: 'FormalProof4FHE.HasteBoots.HayateFinitePath.finishes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFinitePath.finishes

/-- info: 'FormalProof4FHE.HasteBoots.HayateFinitePath.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFinitePath.recorded

/-- info: 'FormalProof4FHE.HasteBoots.HayateFinitePath.probability_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFinitePath.probability_eq

/-- info: 'FormalProof4FHE.HasteBoots.HayateFinitePath.remove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFinitePath.remove

/-- info: 'FormalProof4FHE.HasteBoots.HayateRetries.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRetries.stable

/-- info: 'FormalProof4FHE.HasteBoots.HayateRetries.equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRetries.equal

/-- info: 'FormalProof4FHE.HasteBoots.HayateRetries.actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRetries.actual

/-- info: 'FormalProof4FHE.HasteBoots.HayateRetries.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRetries.value

/-- info: 'FormalProof4FHE.HasteBoots.HayateRetries.short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRetries.short

/-- info: 'FormalProof4FHE.HasteBoots.HayateRetries.exhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRetries.exhaustion

/-- info: 'FormalProof4FHE.HasteBoots.HayateRetries.reciprocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRetries.reciprocal

/-- info: 'FormalProof4FHE.HasteBoots.HayateRetries.interruption' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRetries.interruption

/-- info: 'FormalProof4FHE.HasteBoots.HayateActual.chronology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateActual.chronology

/-- info: 'FormalProof4FHE.HasteBoots.HayateActual.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateActual.proof

/-- info: 'FormalProof4FHE.HasteBoots.HayateConformance.refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConformance.refines

/-- info: 'FormalProof4FHE.HasteBoots.HayatePq128.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePq128.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayatePq128.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePq128.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayatePq128.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePq128.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayatePq128.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePq128.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateFullEvents.byClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFullEvents.byClaim

/-- info: 'FormalProof4FHE.HasteBoots.HayateFullEvents.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFullEvents.restrict

/-- info: 'FormalProof4FHE.HasteBoots.HayateFullEvents.integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFullEvents.integrable

/-- info: 'FormalProof4FHE.HasteBoots.HayateFullEvents.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFullEvents.mono

/-- info: 'FormalProof4FHE.HasteBoots.HayateFullEvents.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFullEvents.split

/-- info: 'FormalProof4FHE.HasteBoots.HayateApplication.wires' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateApplication.wires

/-- info: 'FormalProof4FHE.HasteBoots.HayateApplication.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateApplication.covered

/-- info: 'FormalProof4FHE.HasteBoots.HayateApplication.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateApplication.total

/-- info: 'FormalProof4FHE.HasteBoots.HayateApplication.pq128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateApplication.pq128

/-- info: 'FormalProof4FHE.HasteBoots.HayateStreamField.trial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStreamField.trial

/-- info: 'FormalProof4FHE.HasteBoots.HayateStreamField.same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStreamField.same

/-- info: 'FormalProof4FHE.HasteBoots.HayateStreamField.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStreamField.result

/-- info: 'FormalProof4FHE.HasteBoots.HayateStreamField.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStreamField.finite

/-- info: 'FormalProof4FHE.HasteBoots.HayateStreamField.sourced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStreamField.sourced

/-- info: 'FormalProof4FHE.HasteBoots.HayateStreamField.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStreamField.complete

/-- info: 'FormalProof4FHE.HasteBoots.HayateStreamField.success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStreamField.success

/-- info: 'FormalProof4FHE.HasteBoots.HayateStreamField.none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStreamField.none

/-- info: 'FormalProof4FHE.HasteBoots.HayateStreamField.on_tape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStreamField.on_tape

/-- info: 'FormalProof4FHE.HasteBoots.HayateReaderProgram.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReaderProgram.fixed

/-- info: 'FormalProof4FHE.HasteBoots.HayateReaderProgram.field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReaderProgram.field

/-- info: 'FormalProof4FHE.HasteBoots.HayateReaderProgram.Step.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReaderProgram.Step.finite

/-- info: 'FormalProof4FHE.HasteBoots.HayateReaderProgram.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReaderProgram.step

/-- info: 'FormalProof4FHE.HasteBoots.HayateReaderProgram.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReaderProgram.finite

/-- info: 'FormalProof4FHE.HasteBoots.HayateReaderProgram.reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReaderProgram.reads

/-- info: 'FormalProof4FHE.HasteBoots.HayateReaderProgram.finishes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReaderProgram.finishes

/-- info: 'FormalProof4FHE.HasteBoots.HayateWordLoop.fits' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWordLoop.fits

/-- info: 'FormalProof4FHE.HasteBoots.HayateWordLoop.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWordLoop.single

/-- info: 'FormalProof4FHE.HasteBoots.HayateWordLoop.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWordLoop.exact

/-- info: 'FormalProof4FHE.HasteBoots.HayateWordLoop.vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWordLoop.vector

/-- info: 'FormalProof4FHE.HasteBoots.HayateWordLoop.retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWordLoop.retained

/-- info: 'FormalProof4FHE.HasteBoots.HayateWordLoop.receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWordLoop.receipt

/-- info: 'FormalProof4FHE.HasteBoots.HayateWordLoop.canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWordLoop.canonical

/-- info: 'FormalProof4FHE.HasteBoots.HayateCallList.yes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCallList.yes

/-- info: 'FormalProof4FHE.HasteBoots.HayateCallList.no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCallList.no

/-- info: 'FormalProof4FHE.HasteBoots.HayateCallList.Logged.prior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCallList.Logged.prior

/-- info: 'FormalProof4FHE.HasteBoots.HayateCallList.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCallList.recorded

/-- info: 'FormalProof4FHE.HasteBoots.HayateCallList.names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCallList.names

/-- info: 'FormalProof4FHE.HasteBoots.HayateCallList.occurs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCallList.occurs

/-- info: 'FormalProof4FHE.HasteBoots.HayateCallList.logged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCallList.logged

/-- info: 'FormalProof4FHE.HasteBoots.HayateFlow.header' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFlow.header

/-- info: 'FormalProof4FHE.HasteBoots.HayateFlow.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFlow.count

/-- info: 'FormalProof4FHE.HasteBoots.HayateFlowState.tagged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFlowState.tagged

/-- info: 'FormalProof4FHE.HasteBoots.HayateFlowState.init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFlowState.init

/-- info: 'FormalProof4FHE.HasteBoots.HayateFlowState.Valid.input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFlowState.Valid.input

/-- info: 'FormalProof4FHE.HasteBoots.HayateFlowState.Valid.seen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFlowState.Valid.seen

/-- info: 'FormalProof4FHE.HasteBoots.HayateFlowState.more' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFlowState.more

/-- info: 'FormalProof4FHE.HasteBoots.HayateFlowState.Valid.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFlowState.Valid.append

/-- info: 'FormalProof4FHE.HasteBoots.HayateFlowState.Valid.bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFlowState.Valid.bytes

/-- info: 'FormalProof4FHE.HasteBoots.HayateFlowState.Valid.field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFlowState.Valid.field

/-- info: 'FormalProof4FHE.HasteBoots.HayateFlowState.Valid.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFlowState.Valid.ordered

/-- info: 'FormalProof4FHE.HasteBoots.HayateFlowLinks.fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFlowLinks.fork

/-- info: 'FormalProof4FHE.HasteBoots.HayateFlowLinks.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFlowLinks.finish

/-- info: 'FormalProof4FHE.HasteBoots.HayateLedger.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLedger.valid

/-- info: 'FormalProof4FHE.HasteBoots.HayateLedger.chronological' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLedger.chronological

/-- info: 'FormalProof4FHE.HasteBoots.HayateLedger.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLedger.ordered

/-- info: 'FormalProof4FHE.HasteBoots.HayateCommands.command' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCommands.command

/-- info: 'FormalProof4FHE.HasteBoots.HayateCommands.program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCommands.program

/-- info: 'FormalProof4FHE.HasteBoots.HayateCommands.accept' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCommands.accept

/-- info: 'FormalProof4FHE.HasteBoots.HayateCommandStep.rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCommandStep.rejected

/-- info: 'FormalProof4FHE.HasteBoots.HayateCommandStep.localStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCommandStep.localStep

/-- info: 'FormalProof4FHE.HasteBoots.HayateCommandStep.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCommandStep.fixed

/-- info: 'FormalProof4FHE.HasteBoots.HayateCommandStep.pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCommandStep.pending

/-- info: 'FormalProof4FHE.HasteBoots.HayateCommandStep.ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCommandStep.ready

/-- info: 'FormalProof4FHE.HasteBoots.HayateCommandStep.safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCommandStep.safe

/-- info: 'FormalProof4FHE.HasteBoots.HayateCommandRun.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCommandRun.valid

/-- info: 'FormalProof4FHE.HasteBoots.HayateCommandRun.walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCommandRun.walk

/-- info: 'FormalProof4FHE.HasteBoots.HayateCommandRun.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCommandRun.ordered

/-- info: 'FormalProof4FHE.HasteBoots.HayateCommandRun.reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCommandRun.reads

/-- info: 'FormalProof4FHE.HasteBoots.HayateCommandSecurity.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCommandSecurity.decoded

/-- info: 'FormalProof4FHE.HasteBoots.HayateCommandSecurity.conforms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCommandSecurity.conforms

/-- info: 'FormalProof4FHE.HasteBoots.HayateArchive.value' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateArchive.value

/-- info: 'FormalProof4FHE.HasteBoots.HayateArchive.next' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateArchive.next

/-- info: 'FormalProof4FHE.HasteBoots.HayateArchive.list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateArchive.list

/-- info: 'FormalProof4FHE.HasteBoots.HayateArchive.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateArchive.same

/-- info: 'FormalProof4FHE.HasteBoots.HayateArchive.entry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateArchive.entry

/-- info: 'FormalProof4FHE.HasteBoots.HayateArchive.returned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateArchive.returned

/-- info: 'FormalProof4FHE.HasteBoots.HayateArchive.found' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateArchive.found

/-- info: 'FormalProof4FHE.HasteBoots.HayateArchive.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateArchive.read

/-- info: 'FormalProof4FHE.HasteBoots.HayateArchive.remembered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateArchive.remembered

/-- info: 'FormalProof4FHE.HasteBoots.HayateArchive.present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateArchive.present

/-- info: 'FormalProof4FHE.HasteBoots.HayateArchive.log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateArchive.log

/-- info: 'FormalProof4FHE.HasteBoots.HayateArchive.localStep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateArchive.localStep

/-- info: 'FormalProof4FHE.HasteBoots.HayateArchive.finite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateArchive.finite

/-- info: 'FormalProof4FHE.HasteBoots.HayateArchive.mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateArchive.mem

/-- info: 'FormalProof4FHE.HasteBoots.HayateArchive.fault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateArchive.fault

/-- info: 'FormalProof4FHE.HasteBoots.HayateArchive.queried' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateArchive.queried

/-- info: 'FormalProof4FHE.HasteBoots.HayateArchive.address' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateArchive.address

/-- info: 'FormalProof4FHE.HasteBoots.HayateArchive.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateArchive.correct

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublication.ofEncoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublication.ofEncoding

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublication.ofReader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublication.ofReader

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublication.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublication.agreement

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublication.equations_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublication.equations_iff

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublication.literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublication.literal

/-- info: 'FormalProof4FHE.HasteBoots.HayateInspection.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateInspection.read

/-- info: 'FormalProof4FHE.HasteBoots.HayateInspection.ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateInspection.ordinary

/-- info: 'FormalProof4FHE.HasteBoots.HayateInspection.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateInspection.decoded

/-- info: 'FormalProof4FHE.HasteBoots.HayateInspection.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateInspection.both

/-- info: 'FormalProof4FHE.HasteBoots.HayateInspection.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateInspection.certified

/-- info: 'FormalProof4FHE.HasteBoots.HayateInspection.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateInspection.ordered

/-- info: 'FormalProof4FHE.HasteBoots.HayateInspection.conforms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateInspection.conforms

/-- info: 'FormalProof4FHE.HasteBoots.HayateReference.asked' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReference.asked

/-- info: 'FormalProof4FHE.HasteBoots.HayateReference.reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReference.reads

/-- info: 'FormalProof4FHE.HasteBoots.HayateReference.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReference.recorded

/-- info: 'FormalProof4FHE.HasteBoots.HayateReference.linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReference.linked

/-- info: 'FormalProof4FHE.HasteBoots.HayateReference.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReference.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateReference.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReference.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateReference.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReference.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateReference.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReference.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateRemoveInspection.reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRemoveInspection.reads

/-- info: 'FormalProof4FHE.HasteBoots.HayateRemoveInspection.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRemoveInspection.same

/-- info: 'FormalProof4FHE.HasteBoots.HayateRemoveInspection.cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRemoveInspection.cost

/-- info: 'FormalProof4FHE.HasteBoots.HayateRemoveInspection.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRemoveInspection.covered

/-- info: 'FormalProof4FHE.HasteBoots.HayateRemoveInspection.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRemoveInspection.transfer

/-- info: 'FormalProof4FHE.HasteBoots.HayateRemoveInspection.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRemoveInspection.total

/-- info: 'FormalProof4FHE.HasteBoots.HayateRemoveInspection.pq128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRemoveInspection.pq128

/-- info: 'FormalProof4FHE.HasteBoots.HayateReply.active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReply.active

/-- info: 'FormalProof4FHE.HasteBoots.HayateReply.field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReply.field

/-- info: 'FormalProof4FHE.HasteBoots.HayateReply.words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReply.words

/-- info: 'FormalProof4FHE.HasteBoots.HayateReply.sextic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReply.sextic

/-- info: 'FormalProof4FHE.HasteBoots.HayateReply.receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReply.receipt

/-- info: 'FormalProof4FHE.HasteBoots.HayateCosets.word64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCosets.word64

/-- info: 'FormalProof4FHE.HasteBoots.HayateCosets.as_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCosets.as_ordered

/-- info: 'FormalProof4FHE.HasteBoots.HayateCosets.prefixBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCosets.prefixBytes

/-- info: 'FormalProof4FHE.HasteBoots.HayateCosets.ordered_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCosets.ordered_eq

/-- info: 'FormalProof4FHE.HasteBoots.HayateCosets.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCosets.exact

/-- info: 'FormalProof4FHE.HasteBoots.HayateCosets.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCosets.recorded

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawPlan.requests' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawPlan.requests

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawPlan.Entry.wire' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawPlan.Entry.wire

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawCharges.draws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawCharges.draws

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawCharges.eraseChild' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawCharges.eraseChild

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawCharges.effective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawCharges.effective

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawCharges.overhead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawCharges.overhead

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawCharges.repeated' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawCharges.repeated

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawCharges.packed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawCharges.packed

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawCharges.shared' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawCharges.shared

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawCharges.tree' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawCharges.tree

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawCharges.pairs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawCharges.pairs

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawCharges.lookup' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawCharges.lookup

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawCharges.batchFold' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawCharges.batchFold

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawCharges.round' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawCharges.round

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawCharges.last' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawCharges.last

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawCharges.lifted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawCharges.lifted

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawCharges.plain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawCharges.plain

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawCharges.queryCounts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawCharges.queryCounts

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawCharges.depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawCharges.depth

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawCharges.role' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawCharges.role

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawCharges.f16' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawCharges.f16

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawCharges.f17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawCharges.f17

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawCharges.ks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawCharges.ks

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawCharges.one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawCharges.one

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawCharges.join' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawCharges.join

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawCharges.one16' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawCharges.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawCharges.one17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawCharges.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawCharges.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawCharges.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawCharges.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawCharges.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawSizes.empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawSizes.empty

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawSizes.cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawSizes.cons

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawSizes.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawSizes.append

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawSizes.repeated' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawSizes.repeated

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawSizes.many' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawSizes.many

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawSizes.packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawSizes.packed

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawSizes.shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawSizes.shared

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawSizes.tree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawSizes.tree

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawSizes.lookup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawSizes.lookup

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawSizes.batchFold' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawSizes.batchFold

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawSizes.round' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawSizes.round

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawSizes.last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawSizes.last

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawSizes.enough' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawSizes.enough

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawSizes.lifted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawSizes.lifted

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawSizes.plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawSizes.plain

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawSizes.fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawSizes.fused

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawSizes.prefixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawSizes.prefixed

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawSizes.rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawSizes.rotation

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawSizes.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawSizes.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayateDrawSizes.plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDrawSizes.plan

/-- info: 'FormalProof4FHE.HasteBoots.HayateTypedInput.descriptor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTypedInput.descriptor

/-- info: 'FormalProof4FHE.HasteBoots.HayateTypedInput.validBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTypedInput.validBasis

/-- info: 'FormalProof4FHE.HasteBoots.HayateTypedInput.validPre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTypedInput.validPre

/-- info: 'FormalProof4FHE.HasteBoots.HayateTypedInput.validLast' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTypedInput.validLast

/-- info: 'FormalProof4FHE.HasteBoots.HayateTypedInput.appendMany' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTypedInput.appendMany

/-- info: 'FormalProof4FHE.HasteBoots.HayateTypedInput.prelude' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTypedInput.prelude

/-- info: 'FormalProof4FHE.HasteBoots.HayateTypedInput.encoded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTypedInput.encoded

/-- info: 'FormalProof4FHE.HasteBoots.HayateTypedInput.recognized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTypedInput.recognized

/-- info: 'FormalProof4FHE.HasteBoots.HayateIdentify.utf8_injective' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateIdentify.utf8_injective

/-- info: 'FormalProof4FHE.HasteBoots.HayateIdentify.parse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateIdentify.parse

/-- info: 'FormalProof4FHE.HasteBoots.HayateIdentify.decoded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateIdentify.decoded

/-- info: 'FormalProof4FHE.HasteBoots.HayateIdentify.unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateIdentify.unique

/-- info: 'FormalProof4FHE.HasteBoots.HayateIdentify.same_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateIdentify.same_prefix

/-- info: 'FormalProof4FHE.HasteBoots.HayateAnswers.restore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAnswers.restore

/-- info: 'FormalProof4FHE.HasteBoots.HayateAnswers.found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAnswers.found

/-- info: 'FormalProof4FHE.HasteBoots.HayateAnswers.completed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAnswers.completed

/-- info: 'FormalProof4FHE.HasteBoots.HayateAnswers.vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAnswers.vector

/-- info: 'FormalProof4FHE.HasteBoots.HayateAnswers.extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAnswers.extension

/-- info: 'FormalProof4FHE.HasteBoots.HayateAnswers.positions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAnswers.positions

/-- info: 'FormalProof4FHE.HasteBoots.HayateTuplePair.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTuplePair.returned

/-- info: 'FormalProof4FHE.HasteBoots.HayateTuplePair.after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTuplePair.after

/-- info: 'FormalProof4FHE.HasteBoots.HayateTuplePair.valid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTuplePair.valid

/-- info: 'FormalProof4FHE.HasteBoots.HayateTuplePair.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTuplePair.pair

/-- info: 'FormalProof4FHE.HasteBoots.HayateTuplePair.retry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTuplePair.retry

/-- info: 'FormalProof4FHE.HasteBoots.HayateDelivered.bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDelivered.bind

/-- info: 'FormalProof4FHE.HasteBoots.HayateDelivered.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDelivered.both

/-- info: 'FormalProof4FHE.HasteBoots.HayateDelivered.sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDelivered.sequence

/-- info: 'FormalProof4FHE.HasteBoots.HayateDelivered.atIndex' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDelivered.atIndex

/-- info: 'FormalProof4FHE.HasteBoots.HayateDelivered.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDelivered.zero

/-- info: 'FormalProof4FHE.HasteBoots.HayateDelivered.simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDelivered.simple

/-- info: 'FormalProof4FHE.HasteBoots.HayateDelivered.multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDelivered.multiple

/-- info: 'FormalProof4FHE.HasteBoots.HayateDelivered.repeated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDelivered.repeated

/-- info: 'FormalProof4FHE.HasteBoots.HayateDelivered.fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDelivered.fused

/-- info: 'FormalProof4FHE.HasteBoots.HayateDelivered.prefix_gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDelivered.prefix_gate

/-- info: 'FormalProof4FHE.HasteBoots.HayateBranches.all_sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBranches.all_sent

/-- info: 'FormalProof4FHE.HasteBoots.HayateBranches.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBranches.full

/-- info: 'FormalProof4FHE.HasteBoots.HayateBranches.kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBranches.kept

/-- info: 'FormalProof4FHE.HasteBoots.HayateBranches.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBranches.transfer

/-- info: 'FormalProof4FHE.HasteBoots.HayateBranches.levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBranches.levels

/-- info: 'FormalProof4FHE.HasteBoots.HayateBranches.agreed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBranches.agreed

/-- info: 'FormalProof4FHE.HasteBoots.HayateSubmissions.registry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSubmissions.registry

/-- info: 'FormalProof4FHE.HasteBoots.HayateSubmissions.lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSubmissions.lookup

/-- info: 'FormalProof4FHE.HasteBoots.HayateSubmissions.publish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSubmissions.publish

/-- info: 'FormalProof4FHE.HasteBoots.HayateSubmissions.single16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSubmissions.single16

/-- info: 'FormalProof4FHE.HasteBoots.HayateSubmissions.single17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSubmissions.single17

/-- info: 'FormalProof4FHE.HasteBoots.HayateSubmissions.singleKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSubmissions.singleKey

/-- info: 'FormalProof4FHE.HasteBoots.HayateSubmissions.fusedData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSubmissions.fusedData

/-- info: 'FormalProof4FHE.HasteBoots.HayateSubmissions.prefixData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSubmissions.prefixData

/-- info: 'FormalProof4FHE.HasteBoots.HayateSubmissions.keyData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSubmissions.keyData

/-- info: 'FormalProof4FHE.HasteBoots.HayateSubmissions.publish_early' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSubmissions.publish_early

/-- info: 'FormalProof4FHE.HasteBoots.HayateWhirMessages.available' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWhirMessages.available

/-- info: 'FormalProof4FHE.HasteBoots.HayateWhirMessages.whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWhirMessages.whole

/-- info: 'FormalProof4FHE.HasteBoots.HayateWhirMessages.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWhirMessages.terminal

/-- info: 'FormalProof4FHE.HasteBoots.HayateWhirMessages.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWhirMessages.step

/-- info: 'FormalProof4FHE.HasteBoots.HayateWhirMessages.layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWhirMessages.layer

/-- info: 'FormalProof4FHE.HasteBoots.HayateWhirMessages.book' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWhirMessages.book

/-- info: 'FormalProof4FHE.HasteBoots.HayateWhirMessages.lifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWhirMessages.lifted

/-- info: 'FormalProof4FHE.HasteBoots.HayateWhirMessages.plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWhirMessages.plain

/-- info: 'FormalProof4FHE.HasteBoots.HayateWhirMessages.rotation_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWhirMessages.rotation_context

/-- info: 'FormalProof4FHE.HasteBoots.HayateWhirMessages.switching_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWhirMessages.switching_context

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningMessages.key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningMessages.key

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningMessages.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningMessages.main

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageMessages.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageMessages.complete

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageMessages.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageMessages.main

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageMessages.key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageMessages.key

/-- info: 'FormalProof4FHE.HasteBoots.HayateAnnouncements.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAnnouncements.fixed

/-- info: 'FormalProof4FHE.HasteBoots.HayateAnnouncements.main_pool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAnnouncements.main_pool

/-- info: 'FormalProof4FHE.HasteBoots.HayateAnnouncements.key_pool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAnnouncements.key_pool

/-- info: 'FormalProof4FHE.HasteBoots.HayateAnnouncements.main_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAnnouncements.main_view

/-- info: 'FormalProof4FHE.HasteBoots.HayateAnnouncements.key_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateAnnouncements.key_view

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicMessages.sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicMessages.sent

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicMessages.policy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicMessages.policy

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicMessages.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicMessages.main

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicMessages.key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicMessages.key

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicMessages.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicMessages.full

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicMessages.precommitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicMessages.precommitted

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicMessages.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicMessages.bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateScheduleCheck.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScheduleCheck.count

/-- info: 'FormalProof4FHE.HasteBoots.HayateScheduleCheck.position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScheduleCheck.position

/-- info: 'FormalProof4FHE.HasteBoots.HayateScheduleCheck.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScheduleCheck.result

/-- info: 'FormalProof4FHE.HasteBoots.HayateDecodedCheck.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDecodedCheck.checked

/-- info: 'FormalProof4FHE.HasteBoots.HayateDecodedCheck.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDecodedCheck.covers

/-- info: 'FormalProof4FHE.HasteBoots.HayateDecodedCheck.stricter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDecodedCheck.stricter

/-- info: 'FormalProof4FHE.HasteBoots.HayateDecodedCheck.secured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDecodedCheck.secured

/-- info: 'FormalProof4FHE.HasteBoots.HayateDecodedCheck.direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDecodedCheck.direct

/-- info: 'FormalProof4FHE.HasteBoots.HayateChecked.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChecked.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateChecked.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChecked.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateChecked.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChecked.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateChecked.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateChecked.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateMessageBytes.sextic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMessageBytes.sextic

/-- info: 'FormalProof4FHE.HasteBoots.HayateMessageBytes.length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMessageBytes.length

/-- info: 'FormalProof4FHE.HasteBoots.HayateMessageBytes.shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMessageBytes.shape

/-- info: 'FormalProof4FHE.HasteBoots.HayateMessageBytes.polynomial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMessageBytes.polynomial

/-- info: 'FormalProof4FHE.HasteBoots.HayateMessageBytes.whir' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMessageBytes.whir

/-- info: 'FormalProof4FHE.HasteBoots.HayateMessageBytes.exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMessageBytes.exact

/-- info: 'FormalProof4FHE.HasteBoots.HayateMessageBytes.coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMessageBytes.coordinates

/-- info: 'FormalProof4FHE.HasteBoots.HayatePayload.occurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePayload.occurrence

/-- info: 'FormalProof4FHE.HasteBoots.HayatePayload.present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePayload.present

/-- info: 'FormalProof4FHE.HasteBoots.HayatePayload.small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePayload.small

/-- info: 'FormalProof4FHE.HasteBoots.HayatePayload.found' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePayload.found

/-- info: 'FormalProof4FHE.HasteBoots.HayatePayload.collected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePayload.collected

/-- info: 'FormalProof4FHE.HasteBoots.HayateMessageRead.supplied' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMessageRead.supplied

/-- info: 'FormalProof4FHE.HasteBoots.HayateMessageRead.both_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMessageRead.both_eq

/-- info: 'FormalProof4FHE.HasteBoots.HayateMessageRead.pair_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMessageRead.pair_eq

/-- info: 'FormalProof4FHE.HasteBoots.HayateMessageRead.ready' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMessageRead.ready

/-- info: 'FormalProof4FHE.HasteBoots.HayateMessageRead.masked' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMessageRead.masked

/-- info: 'FormalProof4FHE.HasteBoots.HayateMessageRead.slots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMessageRead.slots

/-- info: 'FormalProof4FHE.HasteBoots.HayateGkrMessages.decode_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGkrMessages.decode_layer

/-- info: 'FormalProof4FHE.HasteBoots.HayateGkrMessages.decode_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGkrMessages.decode_path

/-- info: 'FormalProof4FHE.HasteBoots.HayateGkrMessages.decode_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGkrMessages.decode_branch

/-- info: 'FormalProof4FHE.HasteBoots.HayateMultiplicity.atIndex' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMultiplicity.atIndex

/-- info: 'FormalProof4FHE.HasteBoots.HayateMultiplicity.no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMultiplicity.no_wrap

/-- info: 'FormalProof4FHE.HasteBoots.HayateMultiplicity.loaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMultiplicity.loaded

/-- info: 'FormalProof4FHE.HasteBoots.HayateMultiplicity.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMultiplicity.decoded

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedMessages.parsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedMessages.parsed

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedMessages.selected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedMessages.selected

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedMessages.repeated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedMessages.repeated

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadWhir.round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadWhir.round

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadWhir.messages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadWhir.messages

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadWhir.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadWhir.terminal

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadWhir.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadWhir.lift

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadWhir.plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadWhir.plain

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadRows.Plan.position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadRows.Plan.position

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadRows.Plan.offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadRows.Plan.offset

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadRows.Plan.parsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadRows.Plan.parsed

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadRows.Plan.answered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadRows.Plan.answered

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadRows.Plan.lifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadRows.Plan.lifted

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadRows.Plan.simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadRows.Plan.simple

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadBatch.parsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadBatch.parsed

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadBatch.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadBatch.checked

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadOpening.answered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadOpening.answered

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadOpening.switched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadOpening.switched

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadOpening.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadOpening.checked

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadOpening.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadOpening.main

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadOpening.key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadOpening.key

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadProducts.plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadProducts.plain

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadProducts.shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadProducts.shared

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadProducts.product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadProducts.product

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadProducts.gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadProducts.gate

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadProducts.sums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadProducts.sums

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadProducts.fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadProducts.fused

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadProducts.keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadProducts.keys

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadPhases.selected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadPhases.selected

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadPhases.middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadPhases.middle

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadPhases.parsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadPhases.parsed

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadPhases.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadPhases.decoded

/-- info: 'FormalProof4FHE.HasteBoots.HayateNativeReader.parsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNativeReader.parsed

/-- info: 'FormalProof4FHE.HasteBoots.HayateParsed.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParsed.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateParsed.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParsed.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateParsed.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParsed.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateParsed.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParsed.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredBytes.shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredBytes.shape

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredBytes.size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredBytes.size

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredBytes.parent_claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredBytes.parent_claims

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredBytes.physical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredBytes.physical

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredBytes.layouts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredBytes.layouts

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredBytes.transforms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredBytes.transforms

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredWeights.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredWeights.add

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredWeights.scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredWeights.scale

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredWeights.expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredWeights.expand

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredWeights.action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredWeights.action

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredOrder.Stage.locate_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredOrder.Stage.locate_slot

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredOrder.Stage.offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredOrder.Stage.offset

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredOrder.Stage.address_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredOrder.Stage.address_slot

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredOrder.Stage.value_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredOrder.Stage.value_slot

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredOrder.Stage.weight_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredOrder.Stage.weight_slot

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredOrder.Stages.locate_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredOrder.Stages.locate_slot

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredOrder.Stages.offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredOrder.Stages.offset

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredOrder.Stages.address' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredOrder.Stages.address

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredOrder.Stages.claim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredOrder.Stages.claim

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredSum.nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredSum.nested

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredSum.horner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredSum.horner

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredSum.powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredSum.powers

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredSum.subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredSum.subgroup

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredSum.target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredSum.target

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredPadding.maximum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredPadding.maximum

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredPadding.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredPadding.covered

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredPadding.zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredPadding.zeros

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredPadding.missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredPadding.missing

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredPadding.shorter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredPadding.shorter

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredPadding.weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredPadding.weight

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredPadding.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredPadding.fits

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredLayout.at_index' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredLayout.at_index

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredLayout.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredLayout.selected

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredLayout.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredLayout.zero

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredLayout.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredLayout.main

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredLayout.key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredLayout.key

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredStages.sized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredStages.sized

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredStages.column_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredStages.column_read

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredStages.at_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredStages.at_stage

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredStages.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredStages.bounded

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredParser.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredParser.decoded

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredParser.limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredParser.limits

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredParser.target_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredParser.target_eq

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredParser.determined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredParser.determined

/-- info: 'FormalProof4FHE.HasteBoots.HayateSparseReader.rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSparseReader.rotation

/-- info: 'FormalProof4FHE.HasteBoots.HayateSparseReader.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSparseReader.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayateSparseSecurity.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSparseSecurity.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateSparseSecurity.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSparseSecurity.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateSparseSecurity.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSparseSecurity.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateSparseSecurity.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSparseSecurity.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredEval.recovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredEval.recovered

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredEval.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredEval.evaluate

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredEval.stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredEval.stage

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredEval.accurate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredEval.accurate

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredEval.reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredEval.reads

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredTop.expanded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredTop.expanded

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredTop.computes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredTop.computes

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredTop.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredTop.sound

/-- info: 'FormalProof4FHE.HasteBoots.HayateDeferredTop.parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDeferredTop.parent

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupTables.of_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupTables.of_nat

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupTables.bit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupTables.bit

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupTables.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupTables.lower

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupTables.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupTables.upper

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupTables.guard_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupTables.guard_row

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupTables.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupTables.initial

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupTables.interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupTables.interior

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupTables.final_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupTables.final_pair

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupTables.top' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupTables.top

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupEntries.lower_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupEntries.lower_iff

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupEntries.upper_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupEntries.upper_iff

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupEntries.guard_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupEntries.guard_iff

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupEntries.first_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupEntries.first_iff

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupEntries.middle_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupEntries.middle_iff

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupEntries.last_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupEntries.last_iff

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupRequests.minus_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupRequests.minus_one

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupRequests.guard_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupRequests.guard_value

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupSources.digit_addr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupSources.digit_addr

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupSources.flag_addr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupSources.flag_addr

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupSources.limb_addr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupSources.limb_addr

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupSources.borrow_addr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupSources.borrow_addr

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupSources.rotated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupSources.rotated

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupSources.read_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupSources.read_key

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupWire.index_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupWire.index_of_lt

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupWire.small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupWire.small

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupWire.request_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupWire.request_at

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupWire.affine_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupWire.affine_at

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupWire.rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupWire.rows

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupWire.slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupWire.slots

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupWire.lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupWire.lengths

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupRead.received' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupRead.received

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupRead.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupRead.ordered

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupRead.before_hash' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupRead.before_hash

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupRead.complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupRead.complete

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupRead.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupRead.checked

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupRead.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupRead.decoded

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupManifest.rotation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupManifest.rotation

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupManifest.switching' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupManifest.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupManifest.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupManifest.same

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupManifest.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupManifest.unique

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupManifest.determined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupManifest.determined

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupCells.supplied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupCells.supplied

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupCells.low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupCells.low

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupCells.high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupCells.high

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupCells.guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupCells.guard

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupCells.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupCells.initial

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupCells.interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupCells.interior

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupCells.final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupCells.final

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupDigits.main_digits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupDigits.main_digits

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupDigits.key_digits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupDigits.key_digits

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupRecovery.rotation_digits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupRecovery.rotation_digits

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupRecovery.switching_digits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupRecovery.switching_digits

/-- info: 'FormalProof4FHE.HasteBoots.HayateRegistryReader.rotated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRegistryReader.rotated

/-- info: 'FormalProof4FHE.HasteBoots.HayateRegistryReader.switched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRegistryReader.switched

/-- info: 'FormalProof4FHE.HasteBoots.HayateRegistrySecurity.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRegistrySecurity.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateRegistrySecurity.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRegistrySecurity.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateRegistrySecurity.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRegistrySecurity.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateRegistrySecurity.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRegistrySecurity.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometry.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometry.zero

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometry.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometry.step

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometry.end_offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometry.end_offset

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometry.sum_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometry.sum_start

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometry.Rotation.offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometry.Rotation.offset

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometry.Rotation.address' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometry.Rotation.address

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometry.Rotation.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometry.Rotation.size

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometry.Switching.address' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometry.Switching.address

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometry.Switching.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometry.Switching.size

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryAddresses.located' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryAddresses.located

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryAddresses.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryAddresses.block

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryAddresses.digit_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryAddresses.digit_at

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryAddresses.product_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryAddresses.product_at

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryAddresses.flag_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryAddresses.flag_at

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryAddresses.key_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryAddresses.key_at

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryAddresses.accumulator_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryAddresses.accumulator_at

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometrySwitching.located' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometrySwitching.located

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometrySwitching.digit_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometrySwitching.digit_at

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometrySwitching.increment_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometrySwitching.increment_at

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometrySwitching.borrow_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometrySwitching.borrow_at

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometrySwitching.key_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometrySwitching.key_at

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometrySwitching.single16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometrySwitching.single16

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometrySwitching.single17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometrySwitching.single17

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryLayout.covered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryLayout.covered

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryLayout.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryLayout.bounded

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryLayout.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryLayout.fits

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryLayout.lookup' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryLayout.lookup

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryLayout.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryLayout.valid

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryLayout.expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryLayout.expansion

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryPlans.rotation_plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryPlans.rotation_plan

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryPlans.switching_plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryPlans.switching_plan

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryPlans.physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryPlans.physical

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryPlans.from_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryPlans.from_source

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryPlans.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryPlans.frame

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryAnswers.address' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryAnswers.address

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryAnswers.at_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryAnswers.at_block

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryAnswers.pad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryAnswers.pad

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryAnswers.unfolds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryAnswers.unfolds

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryAnswers.rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryAnswers.rotation

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryAnswers.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryAnswers.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryAnswers.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryAnswers.single

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryBindings.main_digits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryBindings.main_digits

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryBindings.main_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryBindings.main_flags

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryBindings.key_digits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryBindings.key_digits

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryBindings.key_borrows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryBindings.key_borrows

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryBindings.domains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryBindings.domains

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryBindings.one16' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryBindings.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryBindings.pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryBindings.pinned

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryBindings.rotation_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryBindings.rotation_exact

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryBindings.switching_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryBindings.switching_exact

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryReader.rotated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryReader.rotated

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometryReader.switched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometryReader.switched

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometrySecurity.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometrySecurity.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometrySecurity.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometrySecurity.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometrySecurity.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometrySecurity.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateGeometrySecurity.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGeometrySecurity.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedSource.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedSource.read

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedSource.const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedSource.const

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedSource.private_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedSource.private_row

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedSource.public_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedSource.public_row

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedSource.ntt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedSource.ntt

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedSource.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedSource.covers

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedSource.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedSource.unique

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedSource.compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedSource.compiled

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedSource.residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedSource.residual

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedOrder.short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedOrder.short

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedOrder.long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedOrder.long

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedOrder.chunks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedOrder.chunks

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedOrder.stacked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedOrder.stacked

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedOrder.half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedOrder.half

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedOrder.row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedOrder.row

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedOrder.gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedOrder.gate

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedOrder.padded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedOrder.padded

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedFactors.shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedFactors.shared

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedFactors.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedFactors.single

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedPublic.Region.inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedPublic.Region.inside

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedPublic.Region.outside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedPublic.Region.outside

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedPublic.Region.pins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedPublic.Region.pins

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedPublic.Region.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedPublic.Region.fixed

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedPublic.Region.free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedPublic.Region.free

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedPublic.key_slot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedPublic.key_slot

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedPublic.main_slot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedPublic.main_slot

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedSwitching.concatenated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedSwitching.concatenated

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedSwitching.free_digit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedSwitching.free_digit

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedSwitching.free_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedSwitching.free_value

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedSwitching.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedSwitching.fixed

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedSwitching.input_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedSwitching.input_cell

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedSwitching.cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedSwitching.cell

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedExtraction.reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedExtraction.reverse

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedExtraction.unused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedExtraction.unused

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedExtraction.cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedExtraction.cell

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedExtraction.layout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedExtraction.layout

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedBlindKey.offset_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedBlindKey.offset_val

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedBlindKey.slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedBlindKey.slot

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedBlindKey.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedBlindKey.read

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedBlindKey.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedBlindKey.fixed

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedColumns.active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedColumns.active

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedColumns.join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedColumns.join

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedColumns.stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedColumns.stored

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedColumns.absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedColumns.absent

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedColumns.interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedColumns.interval

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedColumns.borrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedColumns.borrow

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedColumns.free_digit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedColumns.free_digit

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedColumns.free_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedColumns.free_value

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedColumns.free_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedColumns.free_state

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedColumns.free_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedColumns.free_join

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedRotation.key_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedRotation.key_cell

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedRotation.cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedRotation.cell

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedRotation.padding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedRotation.padding

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedRotation.common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedRotation.common

/-- info: 'FormalProof4FHE.HasteBoots.HayatePrefixProduct.active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePrefixProduct.active

/-- info: 'FormalProof4FHE.HasteBoots.HayatePrefixProduct.free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePrefixProduct.free

/-- info: 'FormalProof4FHE.HasteBoots.HayatePrefixProduct.final_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePrefixProduct.final_sum

/-- info: 'FormalProof4FHE.HasteBoots.HayatePrefixProduct.cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePrefixProduct.cell

/-- info: 'FormalProof4FHE.HasteBoots.HayatePrefixProduct.layout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePrefixProduct.layout

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedContinuity.transition' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedContinuity.transition

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedContinuity.wrap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedContinuity.wrap

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedContinuity.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedContinuity.first

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedContinuity.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedContinuity.last

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedContinuity.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedContinuity.advance

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedFused.cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedFused.cell

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedFused.layout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedFused.layout

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedReader.supplied' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedReader.supplied

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedReader.constant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedReader.constant

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedSecurity.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedSecurity.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedSecurity.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedSecurity.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedSecurity.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedSecurity.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedSecurity.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedSecurity.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateRecognize.identified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRecognize.identified

/-- info: 'FormalProof4FHE.HasteBoots.HayateRecognize.list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRecognize.list

/-- info: 'FormalProof4FHE.HasteBoots.HayateRecognize.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRecognize.value

/-- info: 'FormalProof4FHE.HasteBoots.HayateRecognize.registers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRecognize.registers

/-- info: 'FormalProof4FHE.HasteBoots.HayateRecognizeLookup.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRecognizeLookup.start

/-- info: 'FormalProof4FHE.HasteBoots.HayateRecognizeLookup.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRecognizeLookup.main

/-- info: 'FormalProof4FHE.HasteBoots.HayateRecognizeLookup.key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRecognizeLookup.key

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupRoutes.rot_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupRoutes.rot_row

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupRoutes.key_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupRoutes.key_row

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupRoutes.rotation_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupRoutes.rotation_sources

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupRoutes.switching_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupRoutes.switching_sources

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupColumns.row_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupColumns.row_sum

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupColumns.direct_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupColumns.direct_row

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupColumns.linear_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupColumns.linear_row

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupColumns.column_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupColumns.column_row

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupBackend.tasks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupBackend.tasks

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupBackend.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupBackend.realize

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupBackend.rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupBackend.rotation

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupBackend.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupBackend.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupBackend.compile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupBackend.compile

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedCertificates.fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedCertificates.fused

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedCertificates.prefixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedCertificates.prefixed

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedCertificates.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedCertificates.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedSingle.fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedSingle.fused

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedSingle.prefixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedSingle.prefixed

/-- info: 'FormalProof4FHE.HasteBoots.HayatePackedSingle.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePackedSingle.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadSlots.early' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadSlots.early

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadSlots.atStart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadSlots.atStart

/-- info: 'FormalProof4FHE.HasteBoots.HayateReadSlots.scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReadSlots.scan

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimReader.rotated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimReader.rotated

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimReader.switched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimReader.switched

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimReader.main_jobs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimReader.main_jobs

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimReader.key_jobs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimReader.key_jobs

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimPlans.Derives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimPlans.Derives

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimPlans.fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimPlans.fused

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimPlans.prefixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimPlans.prefixed

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimPlans.keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimPlans.keys

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimPlans.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimPlans.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimPlans.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimPlans.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimPlans.oneKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimPlans.oneKey

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimSingle.fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimSingle.fused

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimSingle.prefixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimSingle.prefixed

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimSingle.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimSingle.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimBatch.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimBatch.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimBatch.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimBatch.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimBatch.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimBatch.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimBinding.compose' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimBinding.compose

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimBinding.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimBinding.same

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimBinding.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimBinding.point

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimBinding.bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimBinding.bind

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimBinding.Binding.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimBinding.Binding.restrict

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimRoles.main_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimRoles.main_local

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimRoles.key_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimRoles.key_local

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimCheck.displayed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimCheck.displayed

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimCheck.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimCheck.covers

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimCheck.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimCheck.transfer

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimSecurity.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimSecurity.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimSecurity.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimSecurity.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimSecurity.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimSecurity.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateClaimSecurity.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateClaimSecurity.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateManifestRead.found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateManifestRead.found

/-- info: 'FormalProof4FHE.HasteBoots.HayateManifestRead.exact_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateManifestRead.exact_candidate

/-- info: 'FormalProof4FHE.HasteBoots.HayateManifestRead.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateManifestRead.decoded

/-- info: 'FormalProof4FHE.HasteBoots.HayateManifestRead.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateManifestRead.complete

/-- info: 'FormalProof4FHE.HasteBoots.HayateManifestRead.main_sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateManifestRead.main_sent

/-- info: 'FormalProof4FHE.HasteBoots.HayateManifestRead.key_sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateManifestRead.key_sent

/-- info: 'FormalProof4FHE.HasteBoots.HayateManifestReplies.distinct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateManifestReplies.distinct

/-- info: 'FormalProof4FHE.HasteBoots.HayateManifestReplies.separate' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateManifestReplies.separate

/-- info: 'FormalProof4FHE.HasteBoots.HayateManifestReplies.index_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateManifestReplies.index_ok

/-- info: 'FormalProof4FHE.HasteBoots.HayateManifestReplies.helper' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateManifestReplies.helper

/-- info: 'FormalProof4FHE.HasteBoots.HayateManifestReplies.source' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateManifestReplies.source

/-- info: 'FormalProof4FHE.HasteBoots.HayateManifestReplies.root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateManifestReplies.root

/-- info: 'FormalProof4FHE.HasteBoots.HayateManifestReplies.reconstructed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateManifestReplies.reconstructed

/-- info: 'FormalProof4FHE.HasteBoots.HayateDigestLog.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDigestLog.recorded

/-- info: 'FormalProof4FHE.HasteBoots.HayateDigestLog.receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDigestLog.receipt

/-- info: 'FormalProof4FHE.HasteBoots.HayateDigestLog.stack_receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDigestLog.stack_receipt

/-- info: 'FormalProof4FHE.HasteBoots.HayateDigestLog.bound' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDigestLog.bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateRecordedNames.direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRecordedNames.direct

/-- info: 'FormalProof4FHE.HasteBoots.HayateRecordedNames.rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRecordedNames.rotate

/-- info: 'FormalProof4FHE.HasteBoots.HayateRecordedNames.switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRecordedNames.switch

/-- info: 'FormalProof4FHE.HasteBoots.HayateRecordedNames.main_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRecordedNames.main_bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateRecordedNames.key_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRecordedNames.key_bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateParameterLog.length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParameterLog.length

/-- info: 'FormalProof4FHE.HasteBoots.HayateParameterLog.matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParameterLog.matrix

/-- info: 'FormalProof4FHE.HasteBoots.HayateParameterLog.inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParameterLog.inner

/-- info: 'FormalProof4FHE.HasteBoots.HayateParameterLog.lifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParameterLog.lifted

/-- info: 'FormalProof4FHE.HasteBoots.HayateParameterLog.rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParameterLog.rotation

/-- info: 'FormalProof4FHE.HasteBoots.HayateParameterLog.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParameterLog.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupLog.manifest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupLog.manifest

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupLog.lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupLog.lookup

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupLog.main_receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupLog.main_receipt

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupLog.key_receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupLog.key_receipt

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupLog.main_stacked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupLog.main_stacked

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupLog.key_stacked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupLog.key_stacked

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupLog.main_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupLog.main_direct

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupLog.key_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupLog.key_direct

/-- info: 'FormalProof4FHE.HasteBoots.HayateLoggedReader.rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLoggedReader.rotation

/-- info: 'FormalProof4FHE.HasteBoots.HayateLoggedReader.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLoggedReader.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayateLoggedReader.main_opened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLoggedReader.main_opened

/-- info: 'FormalProof4FHE.HasteBoots.HayateLoggedReader.key_opened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLoggedReader.key_opened

/-- info: 'FormalProof4FHE.HasteBoots.HayateLoggedReader.rotationLog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLoggedReader.rotationLog

/-- info: 'FormalProof4FHE.HasteBoots.HayateLoggedReader.switchingLog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLoggedReader.switchingLog

/-- info: 'FormalProof4FHE.HasteBoots.HayateLoggedSecurity.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLoggedSecurity.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateLoggedSecurity.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLoggedSecurity.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateLoggedSecurity.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLoggedSecurity.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateLoggedSecurity.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLoggedSecurity.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageCost.nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageCost.nil

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageCost.cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageCost.cons

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageCost.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageCost.append

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageCost.uniform' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageCost.uniform

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageCost.consecutive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageCost.consecutive

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageCost.perGate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageCost.perGate

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageCost.retain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageCost.retain

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageCost.unchanged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageCost.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageCost.filter_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageCost.filter_le

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageCost.selected_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageCost.selected_le

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageHeight.digits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageHeight.digits

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageHeight.product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageHeight.product

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageHeight.state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageHeight.state

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageHeight.borrows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageHeight.borrows

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageHeight.keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageHeight.keys

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageHeight.lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageHeight.lookup

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageHeight.mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageHeight.mixed

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningCosts.savings' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningCosts.savings

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningCosts.direct_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningCosts.direct_source

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningCosts.charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningCosts.charged

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningCosts.gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningCosts.gate

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningCosts.prefix_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningCosts.prefix_count

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningCosts.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningCosts.tail

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningCosts.rotation_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningCosts.rotation_rows

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningCosts.rotation_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningCosts.rotation_bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningCosts.rotation_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningCosts.rotation_exact

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningCosts.unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningCosts.unit

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningCosts.key_sources' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningCosts.key_sources

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningCosts.switching_rows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningCosts.switching_rows

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningCosts.switching_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningCosts.switching_bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningCosts.switching_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningCosts.switching_exact

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageQueries.peak_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageQueries.peak_le

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageQueries.le_peak' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageQueries.le_peak

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageQueries.shared_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageQueries.shared_le

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageQueries.rotation_queries' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageQueries.rotation_queries

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageQueries.switching_queries' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageQueries.switching_queries

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageQueries.count' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageQueries.count

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageQueries.rotation_stages' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageQueries.rotation_stages

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageQueries.switching_stages' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageQueries.switching_stages

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageView.equal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageView.equal_iff

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageView.projected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageView.projected

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageView.integer_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageView.integer_sum

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageView.rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageView.rows

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageView.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageView.total

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageView.maximum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageView.maximum

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageView.observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageView.observed

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageView.item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageView.item

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageReceipt.main_used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageReceipt.main_used

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageReceipt.key_used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageReceipt.key_used

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageReceipt.virtual_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageReceipt.virtual_read

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageReceipt.transformed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageReceipt.transformed

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageReceipt.dimensions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageReceipt.dimensions

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageLimits.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageLimits.main

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageLimits.key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageLimits.key

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageLimits.main_decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageLimits.main_decoded

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageLimits.key_decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageLimits.key_decoded

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageLimits.main_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageLimits.main_bounds

/-- info: 'FormalProof4FHE.HasteBoots.HayateStageLimits.key_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStageLimits.key_bounds

/-- info: 'FormalProof4FHE.HasteBoots.HayateTerminalAnswers.reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTerminalAnswers.reduced

/-- info: 'FormalProof4FHE.HasteBoots.HayateTerminalAnswers.at_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTerminalAnswers.at_index

/-- info: 'FormalProof4FHE.HasteBoots.HayateTerminalAnswers.all_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTerminalAnswers.all_rows

/-- info: 'FormalProof4FHE.HasteBoots.HayateTerminalAnswers.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTerminalAnswers.transport

/-- info: 'FormalProof4FHE.HasteBoots.HayateTerminalAnswers.each_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTerminalAnswers.each_iff

/-- info: 'FormalProof4FHE.HasteBoots.HayateFirstSource.header' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFirstSource.header

/-- info: 'FormalProof4FHE.HasteBoots.HayateFirstSource.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFirstSource.same

/-- info: 'FormalProof4FHE.HasteBoots.HayateFirstSource.through' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFirstSource.through

/-- info: 'FormalProof4FHE.HasteBoots.HayateFirstSource.representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFirstSource.representative

/-- info: 'FormalProof4FHE.HasteBoots.HayateFirstSource.located' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFirstSource.located

/-- info: 'FormalProof4FHE.HasteBoots.HayateFirstSource.same_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFirstSource.same_position

/-- info: 'FormalProof4FHE.HasteBoots.HayateFirstSource.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFirstSource.unique

/-- info: 'FormalProof4FHE.HasteBoots.HayateFirstSource.layout' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFirstSource.layout

/-- info: 'FormalProof4FHE.HasteBoots.HayateFirstSource.present' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFirstSource.present

/-- info: 'FormalProof4FHE.HasteBoots.HayateFirstSource.address' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFirstSource.address

/-- info: 'FormalProof4FHE.HasteBoots.HayateTerminalMessages.exact_bytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTerminalMessages.exact_bytes

/-- info: 'FormalProof4FHE.HasteBoots.HayateTerminalMessages.unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTerminalMessages.unique

/-- info: 'FormalProof4FHE.HasteBoots.HayateTerminalRecovery.common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTerminalRecovery.common

/-- info: 'FormalProof4FHE.HasteBoots.HayateTerminalRecovery.backed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTerminalRecovery.backed

/-- info: 'FormalProof4FHE.HasteBoots.HayateTerminalRecovery.consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTerminalRecovery.consistent

/-- info: 'FormalProof4FHE.HasteBoots.HayateTerminalRecovery.repeated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTerminalRecovery.repeated

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarMatrix.projected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarMatrix.projected

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarMatrix.pad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarMatrix.pad

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarMatrix.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarMatrix.read

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarMatrix.injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarMatrix.injective

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarMatrix.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarMatrix.add

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarMatrix.linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarMatrix.linear

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarMatrix.action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarMatrix.action

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarMatrix.multiply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarMatrix.multiply

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarMatrix.extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarMatrix.extension

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarMatrix.unused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarMatrix.unused

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarMatrix.monomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarMatrix.monomial

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarMatrix.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarMatrix.first

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarQuery.head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarQuery.head

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarQuery.take' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarQuery.take

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarQuery.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarQuery.selected

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarQuery.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarQuery.advance

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarQuery.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarQuery.tail

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarQuery.begin_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarQuery.begin_fold

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarQuery.evaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarQuery.evaluation

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarQuery.scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarQuery.scalar

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarWeights.prefix_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarWeights.prefix_query

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarWeights.prefix_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarWeights.prefix_eval

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarWeights.impulse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarWeights.impulse

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarWeights.low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarWeights.low

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarPull.project_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarPull.project_sum

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarPull.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarPull.positive

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarPull.at_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarPull.at_point

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarPull.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarPull.value

/-- info: 'FormalProof4FHE.HasteBoots.HayatePointTape.ask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePointTape.ask

/-- info: 'FormalProof4FHE.HasteBoots.HayatePointTape.draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePointTape.draw

/-- info: 'FormalProof4FHE.HasteBoots.HayatePointTape.layer_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePointTape.layer_run

/-- info: 'FormalProof4FHE.HasteBoots.HayatePointTape.tree_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePointTape.tree_run

/-- info: 'FormalProof4FHE.HasteBoots.HayatePointTape.data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePointTape.data

/-- info: 'FormalProof4FHE.HasteBoots.HayatePointTape.role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePointTape.role

/-- info: 'FormalProof4FHE.HasteBoots.HayatePointTape.at_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePointTape.at_prefix

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupPoint.single' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupPoint.single

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupPoint.multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupPoint.multiple

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupPoint.batched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupPoint.batched

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupPoint.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupPoint.fits

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupPoint.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupPoint.length

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupPoint.low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupPoint.low

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupPoint.direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupPoint.direct

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupPoint.observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupPoint.observed

/-- info: 'FormalProof4FHE.HasteBoots.HayateGateProjection.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGateProjection.one

/-- info: 'FormalProof4FHE.HasteBoots.HayateGateProjection.padded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGateProjection.padded

/-- info: 'FormalProof4FHE.HasteBoots.HayateProjectionGuard.recovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProjectionGuard.recovered

/-- info: 'FormalProof4FHE.HasteBoots.HayateProjectionGuard.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProjectionGuard.unique

/-- info: 'FormalProof4FHE.HasteBoots.HayateProjectionGuard.child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProjectionGuard.child

/-- info: 'FormalProof4FHE.HasteBoots.HayateRepeatedWord.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRepeatedWord.single

/-- info: 'FormalProof4FHE.HasteBoots.HayateRepeatedWord.index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRepeatedWord.index

/-- info: 'FormalProof4FHE.HasteBoots.HayateRepeatedWord.arity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRepeatedWord.arity

/-- info: 'FormalProof4FHE.HasteBoots.HayateRepeatedWord.position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRepeatedWord.position

/-- info: 'FormalProof4FHE.HasteBoots.HayateRepeatedWord.cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRepeatedWord.cell

/-- info: 'FormalProof4FHE.HasteBoots.HayateRepeatedWord.frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRepeatedWord.frozen

/-- info: 'FormalProof4FHE.HasteBoots.HayateRepeatedWord.at_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRepeatedWord.at_row

/-- info: 'FormalProof4FHE.HasteBoots.HayateRepeatedWord.identical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRepeatedWord.identical

/-- info: 'FormalProof4FHE.HasteBoots.HayateRepeatedWord.final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRepeatedWord.final

/-- info: 'FormalProof4FHE.HasteBoots.HayateRepeatedWord.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRepeatedWord.stable

/-- info: 'FormalProof4FHE.HasteBoots.HayateTableAliases.tags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTableAliases.tags

/-- info: 'FormalProof4FHE.HasteBoots.HayateTableAliases.final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTableAliases.final

/-- info: 'FormalProof4FHE.HasteBoots.HayateTableAliases.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTableAliases.stable

/-- info: 'FormalProof4FHE.HasteBoots.HayateSourceOrder.length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSourceOrder.length

/-- info: 'FormalProof4FHE.HasteBoots.HayateSourceOrder.at_gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSourceOrder.at_gate

/-- info: 'FormalProof4FHE.HasteBoots.HayateSourceOrder.block_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSourceOrder.block_at

/-- info: 'FormalProof4FHE.HasteBoots.HayateSourceOrder.at_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSourceOrder.at_source

/-- info: 'FormalProof4FHE.HasteBoots.HayateSourceOrder.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSourceOrder.source

/-- info: 'FormalProof4FHE.HasteBoots.HayateSourceOrder.direct_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSourceOrder.direct_iff

/-- info: 'FormalProof4FHE.HasteBoots.HayateSourceOrder.solo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSourceOrder.solo

/-- info: 'FormalProof4FHE.HasteBoots.HayateSourceOrder.located' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSourceOrder.located

/-- info: 'FormalProof4FHE.HasteBoots.HayateSourceOrder.lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSourceOrder.lookup

/-- info: 'FormalProof4FHE.HasteBoots.HayateSourceGeometry.widths' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSourceGeometry.widths

/-- info: 'FormalProof4FHE.HasteBoots.HayateSourceGeometry.rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSourceGeometry.rotation

/-- info: 'FormalProof4FHE.HasteBoots.HayateSourceGeometry.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSourceGeometry.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayateSourceSelection.parsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSourceSelection.parsed

/-- info: 'FormalProof4FHE.HasteBoots.HayateSourceSelection.pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSourceSelection.pick

/-- info: 'FormalProof4FHE.HasteBoots.HayateSourceSelection.rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSourceSelection.rotation

/-- info: 'FormalProof4FHE.HasteBoots.HayateSourceSelection.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSourceSelection.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayateSourcePull.match_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSourcePull.match_at

/-- info: 'FormalProof4FHE.HasteBoots.HayateSourcePull.matched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSourcePull.matched

/-- info: 'FormalProof4FHE.HasteBoots.HayateSourcePull.slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSourcePull.slot

/-- info: 'FormalProof4FHE.HasteBoots.HayateSourcePull.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSourcePull.covers

/-- info: 'FormalProof4FHE.HasteBoots.HayateSourceCoverage.rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSourceCoverage.rotation

/-- info: 'FormalProof4FHE.HasteBoots.HayateSourceCoverage.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSourceCoverage.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayateViewRows.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateViewRows.realize

/-- info: 'FormalProof4FHE.HasteBoots.HayateViewRows.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateViewRows.main

/-- info: 'FormalProof4FHE.HasteBoots.HayateViewRows.key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateViewRows.key

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupView.rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupView.rotation

/-- info: 'FormalProof4FHE.HasteBoots.HayateLookupView.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLookupView.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayateViewScan.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateViewScan.fixed

/-- info: 'FormalProof4FHE.HasteBoots.HayateViewScan.rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateViewScan.rotation

/-- info: 'FormalProof4FHE.HasteBoots.HayateViewScan.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateViewScan.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningIndex.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningIndex.bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningIndex.opening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningIndex.opening

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningIndex.middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningIndex.middle

/-- info: 'FormalProof4FHE.HasteBoots.HayateViewContext.rotation_jobs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateViewContext.rotation_jobs

/-- info: 'FormalProof4FHE.HasteBoots.HayateViewContext.switching_jobs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateViewContext.switching_jobs

/-- info: 'FormalProof4FHE.HasteBoots.HayateViewContext.rotation_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateViewContext.rotation_context

/-- info: 'FormalProof4FHE.HasteBoots.HayateViewContext.switching_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateViewContext.switching_context

/-- info: 'FormalProof4FHE.HasteBoots.HayateObservedView.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateObservedView.main

/-- info: 'FormalProof4FHE.HasteBoots.HayateObservedView.key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateObservedView.key

/-- info: 'FormalProof4FHE.HasteBoots.HayateViewPages.exposed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateViewPages.exposed

/-- info: 'FormalProof4FHE.HasteBoots.HayateViewPages.rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateViewPages.rotation

/-- info: 'FormalProof4FHE.HasteBoots.HayateViewPages.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateViewPages.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayateNativeViews.fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNativeViews.fused

/-- info: 'FormalProof4FHE.HasteBoots.HayateNativeViews.prefixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNativeViews.prefixed

/-- info: 'FormalProof4FHE.HasteBoots.HayateNativeViews.keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNativeViews.keys

/-- info: 'FormalProof4FHE.HasteBoots.HayateNativeViews.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNativeViews.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateNativeViews.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNativeViews.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateNativeViews.oneKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNativeViews.oneKey

/-- info: 'FormalProof4FHE.HasteBoots.HayateViewCheck.pages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateViewCheck.pages

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarRow.pure_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarRow.pure_low

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarRow.suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarRow.suffix

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarRow.high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarRow.high

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarRow.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarRow.block

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarSource.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarSource.same

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarSource.locate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarSource.locate

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarSource.empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarSource.empty

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarSource.rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarSource.rotation

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarSource.key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarSource.key

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarLocal.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarLocal.selected

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarLocal.rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarLocal.rotation

/-- info: 'FormalProof4FHE.HasteBoots.HayateScalarLocal.key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateScalarLocal.key

/-- info: 'FormalProof4FHE.HasteBoots.HayateProjectedSources.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProjectedSources.unique

/-- info: 'FormalProof4FHE.HasteBoots.HayateProjectedSources.rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProjectedSources.rotation

/-- info: 'FormalProof4FHE.HasteBoots.HayateProjectedSources.key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProjectedSources.key

/-- info: 'FormalProof4FHE.HasteBoots.HayateTerminalLeaf.linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTerminalLeaf.linear

/-- info: 'FormalProof4FHE.HasteBoots.HayateTerminalLeaf.eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTerminalLeaf.eval

/-- info: 'FormalProof4FHE.HasteBoots.HayateTerminalLeaf.authenticated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTerminalLeaf.authenticated

/-- info: 'FormalProof4FHE.HasteBoots.HayateTerminalLeaf.determined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTerminalLeaf.determined

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpenedLeaf.compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpenedLeaf.compatible

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpenedLeaf.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpenedLeaf.correct

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpenedLeaf.rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpenedLeaf.rotation

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpenedLeaf.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpenedLeaf.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayateObservedLeaf.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateObservedLeaf.main

/-- info: 'FormalProof4FHE.HasteBoots.HayateObservedLeaf.key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateObservedLeaf.key

/-- info: 'FormalProof4FHE.HasteBoots.HayateLeafPages.exposed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLeafPages.exposed

/-- info: 'FormalProof4FHE.HasteBoots.HayateLeafPages.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLeafPages.length

/-- info: 'FormalProof4FHE.HasteBoots.HayateLeafPages.rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLeafPages.rotation

/-- info: 'FormalProof4FHE.HasteBoots.HayateLeafPages.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLeafPages.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayateNativeLeaves.fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNativeLeaves.fused

/-- info: 'FormalProof4FHE.HasteBoots.HayateNativeLeaves.prefixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNativeLeaves.prefixed

/-- info: 'FormalProof4FHE.HasteBoots.HayateNativeLeaves.keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNativeLeaves.keys

/-- info: 'FormalProof4FHE.HasteBoots.HayateNativeLeaves.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNativeLeaves.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateNativeLeaves.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNativeLeaves.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateNativeLeaves.oneKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNativeLeaves.oneKey

/-- info: 'FormalProof4FHE.HasteBoots.HayateLeafCheck.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLeafCheck.checked

/-- info: 'FormalProof4FHE.HasteBoots.HayateLeafCheck.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLeafCheck.covers

/-- info: 'FormalProof4FHE.HasteBoots.HayateLeafCheck.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLeafCheck.transfer

/-- info: 'FormalProof4FHE.HasteBoots.HayateLeafSecurity.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLeafSecurity.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateLeafSecurity.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLeafSecurity.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateLeafSecurity.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLeafSecurity.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateLeafSecurity.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLeafSecurity.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateDelayed.Plan.tree' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDelayed.Plan.tree

/-- info: 'FormalProof4FHE.HasteBoots.HayateDelayed.Plan.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDelayed.Plan.covered

/-- info: 'FormalProof4FHE.HasteBoots.HayateDelayed.Plan.restore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDelayed.Plan.restore

/-- info: 'FormalProof4FHE.HasteBoots.HayateDelayed.Plan.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDelayed.Plan.unchanged

/-- info: 'FormalProof4FHE.HasteBoots.HayateDelayedSupply.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDelayedSupply.transport

/-- info: 'FormalProof4FHE.HasteBoots.HayateDelayedSupply.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDelayedSupply.fixed

/-- info: 'FormalProof4FHE.HasteBoots.HayateDelayedSupply.restore_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDelayedSupply.restore_main

/-- info: 'FormalProof4FHE.HasteBoots.HayateDelayedSupply.restore_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDelayedSupply.restore_key

/-- info: 'FormalProof4FHE.HasteBoots.HayateDelayedSupply.main_pool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDelayedSupply.main_pool

/-- info: 'FormalProof4FHE.HasteBoots.HayateDelayedSupply.key_pool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDelayedSupply.key_pool

/-- info: 'FormalProof4FHE.HasteBoots.HayateJointOrder.joined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateJointOrder.joined

/-- info: 'FormalProof4FHE.HasteBoots.HayateJointOrder.known' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateJointOrder.known

/-- info: 'FormalProof4FHE.HasteBoots.HayateJointOrder.hidden' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateJointOrder.hidden

/-- info: 'FormalProof4FHE.HasteBoots.HayateJointOrder.at_rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateJointOrder.at_rotation

/-- info: 'FormalProof4FHE.HasteBoots.HayateJointOrder.at_switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateJointOrder.at_switch

/-- info: 'FormalProof4FHE.HasteBoots.HayateJointOrder.groups' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateJointOrder.groups

/-- info: 'FormalProof4FHE.HasteBoots.HayateJointOrder.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateJointOrder.full

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicLayout.rebuild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicLayout.rebuild

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicLayout.frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicLayout.frozen

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicLayout.predict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicLayout.predict

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicLayout.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicLayout.transport

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementWords.halves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementWords.halves

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementWords.residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementWords.residue

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementWords.nand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementWords.nand

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementWords.represented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementWords.represented

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementWords.combined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementWords.combined

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementWords.front' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementWords.front

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementWords.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementWords.valid

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementWords.equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementWords.equivalent

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementWords.recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementWords.recovery

/-- info: 'FormalProof4FHE.HasteBoots.HayateSetupBytes.expected_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSetupBytes.expected_inj

/-- info: 'FormalProof4FHE.HasteBoots.HayateSetupBytes.positions' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSetupBytes.positions

/-- info: 'FormalProof4FHE.HasteBoots.HayateSetupBytes.switch_positions' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSetupBytes.switch_positions

/-- info: 'FormalProof4FHE.HasteBoots.HayateParentBytes.main_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParentBytes.main_exact

/-- info: 'FormalProof4FHE.HasteBoots.HayateParentBytes.key_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParentBytes.key_exact

/-- info: 'FormalProof4FHE.HasteBoots.HayateParentBytes.main_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParentBytes.main_once

/-- info: 'FormalProof4FHE.HasteBoots.HayateParentBytes.key_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParentBytes.key_once

/-- info: 'FormalProof4FHE.HasteBoots.HayateParentRoots.length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParentRoots.length

/-- info: 'FormalProof4FHE.HasteBoots.HayateParentRoots.block_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParentRoots.block_length

/-- info: 'FormalProof4FHE.HasteBoots.HayateParentRoots.switch_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParentRoots.switch_length

/-- info: 'FormalProof4FHE.HasteBoots.HayateParentRoots.size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParentRoots.size

/-- info: 'FormalProof4FHE.HasteBoots.HayateParentRoots.key_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParentRoots.key_size

/-- info: 'FormalProof4FHE.HasteBoots.HayateParentRoots.values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParentRoots.values

/-- info: 'FormalProof4FHE.HasteBoots.HayateParentRoots.main_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParentRoots.main_order

/-- info: 'FormalProof4FHE.HasteBoots.HayateParentRoots.key_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParentRoots.key_order

/-- info: 'FormalProof4FHE.HasteBoots.HayateParentRoots.prior' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParentRoots.prior

/-- info: 'FormalProof4FHE.HasteBoots.HayateParentRoots.early_main' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParentRoots.early_main

/-- info: 'FormalProof4FHE.HasteBoots.HayateParentRoots.early_key' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParentRoots.early_key

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicClaim.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicClaim.same

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicClaim.front' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicClaim.front

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicClaim.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicClaim.trace

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicClaim.recovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicClaim.recovered

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicClaim.failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicClaim.failure

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicClaim.sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicClaim.sent

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicClaim.repeats' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicClaim.repeats

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicClaim.same_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicClaim.same_statement

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementReader.trailing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementReader.trailing

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementReader.context_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementReader.context_iff

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementReader.primary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementReader.primary

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementReader.secondary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementReader.secondary

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementTransfer.reports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementTransfer.reports

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementTransfer.event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementTransfer.event

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementTransfer.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementTransfer.transfer

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementSecurity.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementSecurity.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementSecurity.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementSecurity.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementSecurity.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementSecurity.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementSecurity.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementSecurity.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementMatch.operands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementMatch.operands

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementMatch.exact_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementMatch.exact_match

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementMatch.main_early' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementMatch.main_early

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementMatch.key_early' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementMatch.key_early

/-- info: 'FormalProof4FHE.HasteBoots.HayateFrameCheck.agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFrameCheck.agrees

/-- info: 'FormalProof4FHE.HasteBoots.HayateFrameCheck.permitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFrameCheck.permitted

/-- info: 'FormalProof4FHE.HasteBoots.HayateFrameCheck.compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFrameCheck.compare

/-- info: 'FormalProof4FHE.HasteBoots.HayateFrameCheck.claim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFrameCheck.claim

/-- info: 'FormalProof4FHE.HasteBoots.HayateFixedBytes.complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFixedBytes.complete

/-- info: 'FormalProof4FHE.HasteBoots.HayateFixedBytes.exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFixedBytes.exact

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningPage.enough' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningPage.enough

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningPage.at_opening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningPage.at_opening

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementEvidence.main_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementEvidence.main_unique

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementEvidence.key_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementEvidence.key_unique

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementEvidence.inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementEvidence.inputs

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementEvidence.primary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementEvidence.primary

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementEvidence.switched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementEvidence.switched

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementAudit.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementAudit.first

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementAudit.second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementAudit.second

/-- info: 'FormalProof4FHE.HasteBoots.HayateParentOrder.empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParentOrder.empty

/-- info: 'FormalProof4FHE.HasteBoots.HayateParentOrder.Progress.more' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParentOrder.Progress.more

/-- info: 'FormalProof4FHE.HasteBoots.HayateParentOrder.Progress.snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParentOrder.Progress.snoc

/-- info: 'FormalProof4FHE.HasteBoots.HayateBookOrder.sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBookOrder.sorted

/-- info: 'FormalProof4FHE.HasteBoots.HayateBookOrder.commands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBookOrder.commands

/-- info: 'FormalProof4FHE.HasteBoots.HayateBookOrder.pages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBookOrder.pages

/-- info: 'FormalProof4FHE.HasteBoots.HayateBookOrder.retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBookOrder.retained

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementPair.identical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementPair.identical

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementPair.shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementPair.shared

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileResult.Guarantee.inspected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileResult.Guarantee.inspected

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileResult.Guarantee.evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileResult.Guarantee.evidence

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileResult.Guarantee.ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileResult.Guarantee.ordinary

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileResult.Guarantee.pq128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileResult.Guarantee.pq128

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileResult.normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileResult.normalized

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileResult.prove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileResult.prove

/-- info: 'FormalProof4FHE.HasteBoots.HayateCombinedPages.paired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCombinedPages.paired

/-- info: 'FormalProof4FHE.HasteBoots.HayateCombinedPages.outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCombinedPages.outside

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileBytes.product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileBytes.product

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileBytes.basis_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileBytes.basis_order

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileBytes.count' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileBytes.count

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileBytes.small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileBytes.small

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileBytes.descriptor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileBytes.descriptor

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileBytes.word_bytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileBytes.word_bytes

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileBytes.initial' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileBytes.initial

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileBytes.tagged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileBytes.tagged

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileBytes.distinct' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileBytes.distinct

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileBytes.fits' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileBytes.fits

/-- info: 'FormalProof4FHE.HasteBoots.HayateParameterBytes.queries' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParameterBytes.queries

/-- info: 'FormalProof4FHE.HasteBoots.HayateParameterBytes.sizes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParameterBytes.sizes

/-- info: 'FormalProof4FHE.HasteBoots.HayateParameterBytes.order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParameterBytes.order

/-- info: 'FormalProof4FHE.HasteBoots.HayateParameterBytes.disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParameterBytes.disjoint

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileHeader.frames' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileHeader.frames

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileHeader.original' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileHeader.original

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileHeader.profile_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileHeader.profile_injective

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileHeader.unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileHeader.unique

/-- info: 'FormalProof4FHE.HasteBoots.HayateParameterReceipt.all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParameterReceipt.all

/-- info: 'FormalProof4FHE.HasteBoots.HayateParameterReceipt.extra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParameterReceipt.extra

/-- info: 'FormalProof4FHE.HasteBoots.HayateParameterReceipt.matrices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParameterReceipt.matrices

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileGuard.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileGuard.covered

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileGuard.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileGuard.checked

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileRun.receipts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileRun.receipts

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileRun.observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileRun.observed

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileSecurity.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileSecurity.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileSecurity.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileSecurity.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileSecurity.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileSecurity.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileSecurity.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileSecurity.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningHeader.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningHeader.decoded

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningHeader.rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningHeader.rotation

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningHeader.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningHeader.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningHeader.at_page' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningHeader.at_page

/-- info: 'FormalProof4FHE.HasteBoots.HayateNativeHeaders.fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNativeHeaders.fused

/-- info: 'FormalProof4FHE.HasteBoots.HayateNativeHeaders.prefixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNativeHeaders.prefixed

/-- info: 'FormalProof4FHE.HasteBoots.HayateNativeHeaders.keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNativeHeaders.keys

/-- info: 'FormalProof4FHE.HasteBoots.HayateNativeHeaders.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNativeHeaders.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateNativeHeaders.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNativeHeaders.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateNativeHeaders.oneKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateNativeHeaders.oneKey

/-- info: 'FormalProof4FHE.HasteBoots.HayateRootEvidence.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRootEvidence.ordered

/-- info: 'FormalProof4FHE.HasteBoots.HayateRootEvidence.geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRootEvidence.geometry

/-- info: 'FormalProof4FHE.HasteBoots.HayateRootEvidence.section_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRootEvidence.section_eq

/-- info: 'FormalProof4FHE.HasteBoots.HayateRootEvidence.keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRootEvidence.keys

/-- info: 'FormalProof4FHE.HasteBoots.HayateCommandOrigin.reject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCommandOrigin.reject

/-- info: 'FormalProof4FHE.HasteBoots.HayateCommandOrigin.localStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCommandOrigin.localStep

/-- info: 'FormalProof4FHE.HasteBoots.HayateCommandOrigin.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCommandOrigin.fixed

/-- info: 'FormalProof4FHE.HasteBoots.HayateCommandOrigin.extend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCommandOrigin.extend

/-- info: 'FormalProof4FHE.HasteBoots.HayateCommandOrigin.active' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCommandOrigin.active

/-- info: 'FormalProof4FHE.HasteBoots.HayateCommandOrigin.ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCommandOrigin.ready

/-- info: 'FormalProof4FHE.HasteBoots.HayateCommandOrigin.safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCommandOrigin.safe

/-- info: 'FormalProof4FHE.HasteBoots.HayateCommandOrigin.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCommandOrigin.initial

/-- info: 'FormalProof4FHE.HasteBoots.HayateBookOrigin.encode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBookOrigin.encode

/-- info: 'FormalProof4FHE.HasteBoots.HayateBookOrigin.initial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBookOrigin.initial

/-- info: 'FormalProof4FHE.HasteBoots.HayateBookOrigin.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBookOrigin.unique

/-- info: 'FormalProof4FHE.HasteBoots.HayateBookOrigin.pages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBookOrigin.pages

/-- info: 'FormalProof4FHE.HasteBoots.HayateBookOrigin.follows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBookOrigin.follows

/-- info: 'FormalProof4FHE.HasteBoots.HayateBookOrigin.commanded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBookOrigin.commanded

/-- info: 'FormalProof4FHE.HasteBoots.HayateBookOrigin.at_page' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBookOrigin.at_page

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementContinuity.absent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementContinuity.absent

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementContinuity.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementContinuity.same

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementContinuity.secondary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementContinuity.secondary

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementContinuity.relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementContinuity.relative

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementPages.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementPages.first

/-- info: 'FormalProof4FHE.HasteBoots.HayateStatementPages.second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStatementPages.second

/-- info: 'FormalProof4FHE.HasteBoots.HayateSetupEvidence.first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSetupEvidence.first

/-- info: 'FormalProof4FHE.HasteBoots.HayateSetupEvidence.unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSetupEvidence.unique

/-- info: 'FormalProof4FHE.HasteBoots.HayateSetupEvidence.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSetupEvidence.bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateFixedProfile.supplied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFixedProfile.supplied

/-- info: 'FormalProof4FHE.HasteBoots.HayateFixedProfile.observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFixedProfile.observed

/-- info: 'FormalProof4FHE.HasteBoots.HayateWireSelectors.present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWireSelectors.present

/-- info: 'FormalProof4FHE.HasteBoots.HayateWireSelectors.resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWireSelectors.resolves

/-- info: 'FormalProof4FHE.HasteBoots.HayateWireSelectors.Program.matched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWireSelectors.Program.matched

/-- info: 'FormalProof4FHE.HasteBoots.HayateWireSelectors.Program.resolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWireSelectors.Program.resolved

/-- info: 'FormalProof4FHE.HasteBoots.HayateWireFrames.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWireFrames.checked

/-- info: 'FormalProof4FHE.HasteBoots.HayateWireFrames.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWireFrames.accepted

/-- info: 'FormalProof4FHE.HasteBoots.HayateWireFrames.exactTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWireFrames.exactTrace

/-- info: 'FormalProof4FHE.HasteBoots.HayateWirePacket.reject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWirePacket.reject

/-- info: 'FormalProof4FHE.HasteBoots.HayateWirePacket.data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWirePacket.data

/-- info: 'FormalProof4FHE.HasteBoots.HayateWirePacket.breach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWirePacket.breach

/-- info: 'FormalProof4FHE.HasteBoots.HayateWireRisk.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWireRisk.bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateWireSecurity.protocol17With' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWireSecurity.protocol17With

/-- info: 'FormalProof4FHE.HasteBoots.HayateWireSecurity.one17With' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWireSecurity.one17With

/-- info: 'FormalProof4FHE.HasteBoots.HayateWireSecurity.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWireSecurity.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateWireSecurity.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWireSecurity.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateWireBytes.input' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWireBytes.input

/-- info: 'FormalProof4FHE.HasteBoots.HayateWireBytes.gate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWireBytes.gate

/-- info: 'FormalProof4FHE.HasteBoots.HayateWireBytes.invalid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWireBytes.invalid

/-- info: 'FormalProof4FHE.HasteBoots.HayateWireBytes.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWireBytes.checked

/-- info: 'FormalProof4FHE.HasteBoots.HayateWirePlaintext.contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWirePlaintext.contains

/-- info: 'FormalProof4FHE.HasteBoots.HayateWirePlaintext.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWirePlaintext.total

/-- info: 'FormalProof4FHE.HasteBoots.HayateWirePlaintext.pq128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWirePlaintext.pq128

/-- info: 'FormalProof4FHE.HasteBoots.HayateOracleSetup.Answers.unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOracleSetup.Answers.unique

/-- info: 'FormalProof4FHE.HasteBoots.HayateOracleSetup.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOracleSetup.decoded

/-- info: 'FormalProof4FHE.HasteBoots.HayateOracleSetup.named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOracleSetup.named

/-- info: 'FormalProof4FHE.HasteBoots.HayateOracleSetup.Named.public' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOracleSetup.Named.public

/-- info: 'FormalProof4FHE.HasteBoots.HayateOracleSetup.Named.pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOracleSetup.Named.pinned

/-- info: 'FormalProof4FHE.HasteBoots.HayateDriverMap.ask' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDriverMap.ask

/-- info: 'FormalProof4FHE.HasteBoots.HayateDriverMap.execute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDriverMap.execute

/-- info: 'FormalProof4FHE.HasteBoots.HayateDriverMap.move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDriverMap.move

/-- info: 'FormalProof4FHE.HasteBoots.HayateDriverMap.atTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDriverMap.atTime

/-- info: 'FormalProof4FHE.HasteBoots.HayateDriverMap.suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDriverMap.suffix

/-- info: 'FormalProof4FHE.HasteBoots.HayateDriverMap.request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDriverMap.request

/-- info: 'FormalProof4FHE.HasteBoots.HayatePrefetch.read_hash' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePrefetch.read_hash

/-- info: 'FormalProof4FHE.HasteBoots.HayatePrefetch.after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePrefetch.after

/-- info: 'FormalProof4FHE.HasteBoots.HayatePrefetch.before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePrefetch.before

/-- info: 'FormalProof4FHE.HasteBoots.HayatePrefetch.ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePrefetch.ready

/-- info: 'FormalProof4FHE.HasteBoots.HayatePrefetch.receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePrefetch.receipt

/-- info: 'FormalProof4FHE.HasteBoots.HayatePrefetch.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePrefetch.full

/-- info: 'FormalProof4FHE.HasteBoots.HayatePrefetch.requests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePrefetch.requests

/-- info: 'FormalProof4FHE.HasteBoots.HayateParameterSizes.lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParameterSizes.lengths

/-- info: 'FormalProof4FHE.HasteBoots.HayateParameterSizes.limit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParameterSizes.limit

/-- info: 'FormalProof4FHE.HasteBoots.HayateParameterSizes.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateParameterSizes.fits

/-- info: 'FormalProof4FHE.HasteBoots.HayateSetupDriver.calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSetupDriver.calls

/-- info: 'FormalProof4FHE.HasteBoots.HayateSetupDriver.run_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSetupDriver.run_eq

/-- info: 'FormalProof4FHE.HasteBoots.HayateSetupDriver.request_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSetupDriver.request_eq

/-- info: 'FormalProof4FHE.HasteBoots.HayateSetupDriver.supplied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSetupDriver.supplied

/-- info: 'FormalProof4FHE.HasteBoots.HayateSetupDriver.accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSetupDriver.accepts

/-- info: 'FormalProof4FHE.HasteBoots.HayateSetupResult.observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSetupResult.observed

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashProgram.bind_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashProgram.bind_value

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashProgram.bind_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashProgram.bind_trace

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashProgram.hash_value' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashProgram.hash_value

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashProgram.step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashProgram.step

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashProgram.answer' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashProgram.answer

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashProgram.bind_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashProgram.bind_fit

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashProgram.bind_loaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashProgram.bind_loaded

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashProgram.fit_hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashProgram.fit_hash

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashProgram.loaded_hash' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashProgram.loaded_hash

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashDriver.after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashDriver.after

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashDriver.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashDriver.advance

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashDriver.segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashDriver.segment

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashDriver.loaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashDriver.loaded

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashDriver.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashDriver.full

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashDriver.requests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashDriver.requests

/-- info: 'FormalProof4FHE.HasteBoots.HayateTreeRun.pairs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTreeRun.pairs

/-- info: 'FormalProof4FHE.HasteBoots.HayateTreeRun.paired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTreeRun.paired

/-- info: 'FormalProof4FHE.HasteBoots.HayateTreeRun.level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTreeRun.level

/-- info: 'FormalProof4FHE.HasteBoots.HayateTreeRun.ascend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTreeRun.ascend

/-- info: 'FormalProof4FHE.HasteBoots.HayateTreeRun.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTreeRun.complete

/-- info: 'FormalProof4FHE.HasteBoots.HayateTreePage.collect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTreePage.collect

/-- info: 'FormalProof4FHE.HasteBoots.HayateTreePage.opened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTreePage.opened

/-- info: 'FormalProof4FHE.HasteBoots.HayateTreePage.reduce_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTreePage.reduce_fit

/-- info: 'FormalProof4FHE.HasteBoots.HayateTreePage.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTreePage.fits

/-- info: 'FormalProof4FHE.HasteBoots.HayateTreePage.fitsBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTreePage.fitsBase

/-- info: 'FormalProof4FHE.HasteBoots.HayateTreePage.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateTreePage.checked

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyCodewords.exact_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyCodewords.exact_word

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyCodewords.scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyCodewords.scalar

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyCodewords.evaluated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyCodewords.evaluated

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashList.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashList.result

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashList.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashList.length

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashList.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashList.fits

/-- info: 'FormalProof4FHE.HasteBoots.HayateHashList.seen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateHashList.seen

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyGroup.length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyGroup.length

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyGroup.separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyGroup.separate

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyGroup.computed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyGroup.computed

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyGroup.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyGroup.count

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyGroup.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyGroup.fits

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyGroup.receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyGroup.receipt

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyGroup.loaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyGroup.loaded

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyShape.identified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyShape.identified

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyShape.slots' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyShape.slots

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyShape.common' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyShape.common

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyShape.position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyShape.position

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyShape.heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyShape.heights

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyShape.width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyShape.width

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyShape.localIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyShape.localIndex

/-- info: 'FormalProof4FHE.HasteBoots.HayateGroupPins.pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGroupPins.pin

/-- info: 'FormalProof4FHE.HasteBoots.HayateGroupPins.descriptors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGroupPins.descriptors

/-- info: 'FormalProof4FHE.HasteBoots.HayateGroupPins.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGroupPins.one

/-- info: 'FormalProof4FHE.HasteBoots.HayateGroupPins.confirmed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateGroupPins.confirmed

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeySections.slice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeySections.slice

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeySections.mainPosition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeySections.mainPosition

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeySections.heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeySections.heights

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeySections.rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeySections.rotation

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeySections.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeySections.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyPair.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyPair.result

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyPair.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyPair.count

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyPair.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyPair.fits

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyPair.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyPair.split

/-- info: 'FormalProof4FHE.HasteBoots.HayatePreprocess.counts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePreprocess.counts

/-- info: 'FormalProof4FHE.HasteBoots.HayatePreprocess.bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePreprocess.bound

/-- info: 'FormalProof4FHE.HasteBoots.HayatePreprocess.parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePreprocess.parameters

/-- info: 'FormalProof4FHE.HasteBoots.HayatePreprocess.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePreprocess.result

/-- info: 'FormalProof4FHE.HasteBoots.HayatePreprocess.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePreprocess.count

/-- info: 'FormalProof4FHE.HasteBoots.HayatePreprocess.mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePreprocess.mem

/-- info: 'FormalProof4FHE.HasteBoots.HayatePreprocess.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePreprocess.fits

/-- info: 'FormalProof4FHE.HasteBoots.HayatePreprocess.loaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePreprocess.loaded

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyMatch.from_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyMatch.from_named

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyMatch.rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyMatch.rotation

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyMatch.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyMatch.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyMatch.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyMatch.both

/-- info: 'FormalProof4FHE.HasteBoots.HayatePreprocessed.supplied' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePreprocessed.supplied

/-- info: 'FormalProof4FHE.HasteBoots.HayatePreprocessed.loaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePreprocessed.loaded

/-- info: 'FormalProof4FHE.HasteBoots.HayatePreprocessed.run_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePreprocessed.run_eq

/-- info: 'FormalProof4FHE.HasteBoots.HayatePreprocessed.snapshot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePreprocessed.snapshot

/-- info: 'FormalProof4FHE.HasteBoots.HayatePreprocessed.accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePreprocessed.accepts

/-- info: 'FormalProof4FHE.HasteBoots.HayateOnline.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOnline.split

/-- info: 'FormalProof4FHE.HasteBoots.HayateOnline.extra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOnline.extra

/-- info: 'FormalProof4FHE.HasteBoots.HayateOnlineGuard.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOnlineGuard.regular

/-- info: 'FormalProof4FHE.HasteBoots.HayateOnlineGuard.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOnlineGuard.checked

/-- info: 'FormalProof4FHE.HasteBoots.HayateCheckedPaths.smaller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCheckedPaths.smaller

/-- info: 'FormalProof4FHE.HasteBoots.HayateCheckedPaths.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCheckedPaths.transfer

/-- info: 'FormalProof4FHE.HasteBoots.HayateOnlineResult.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOnlineResult.checked

/-- info: 'FormalProof4FHE.HasteBoots.HayateOnlineResult.prove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOnlineResult.prove

/-- info: 'FormalProof4FHE.HasteBoots.HayateOnlineSecurity.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOnlineSecurity.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateOnlineSecurity.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOnlineSecurity.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateOnlineSecurity.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOnlineSecurity.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateOnlineSecurity.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOnlineSecurity.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateFirstHash.begin_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFirstHash.begin_eq

/-- info: 'FormalProof4FHE.HasteBoots.HayateFirstHash.equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFirstHash.equal

/-- info: 'FormalProof4FHE.HasteBoots.HayateDriverHistory.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDriverHistory.recorded

/-- info: 'FormalProof4FHE.HasteBoots.HayateDriverHistory.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDriverHistory.exact

/-- info: 'FormalProof4FHE.HasteBoots.HayateDriverHistory.from_commands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateDriverHistory.from_commands

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicStart.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicStart.first

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicStart.equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicStart.equal

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicStart.reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicStart.reads

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicStart.linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicStart.linked

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicPaths.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicPaths.checked

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicPaths.previous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicPaths.previous

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicPaths.evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicPaths.evidence

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicPaths.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicPaths.cover

/-- info: 'FormalProof4FHE.HasteBoots.HayateOnlineComparison.stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOnlineComparison.stored

/-- info: 'FormalProof4FHE.HasteBoots.HayateOnlineComparison.reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOnlineComparison.reverse

/-- info: 'FormalProof4FHE.HasteBoots.HayateOnlineComparison.equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOnlineComparison.equivalent

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicResult.proveWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicResult.proveWith

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicResult.prove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicResult.prove

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicSecurity.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicSecurity.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicSecurity.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicSecurity.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicSecurity.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicSecurity.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicSecurity.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicSecurity.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateWireEvents.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWireEvents.bound

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicProgram.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicProgram.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicProgram.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicProgram.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicProgram.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicProgram.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicProgram.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicProgram.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateSetupTrace.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSetupTrace.one

/-- info: 'FormalProof4FHE.HasteBoots.HayateSetupTrace.segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSetupTrace.segment

/-- info: 'FormalProof4FHE.HasteBoots.HayateSetupTrace.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSetupTrace.complete

/-- info: 'FormalProof4FHE.HasteBoots.HayateSetupTrace.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSetupTrace.split

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicTrace.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicTrace.exact

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicTrace.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicTrace.count

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicTrace.loaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicTrace.loaded

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicTrace.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicTrace.split

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicTrace.accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicTrace.accepts

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicInspection.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicInspection.regular

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicInspection.strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicInspection.strict

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicInspection.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicInspection.transfer

/-- info: 'FormalProof4FHE.HasteBoots.HayatePublicInspection.observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayatePublicInspection.observed

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyTransform.high' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyTransform.high

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyTransform.halves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyTransform.halves

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyTransform.even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyTransform.even

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyTransform.odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyTransform.odd

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyTransform.transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyTransform.transform

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyEvaluation.padding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyEvaluation.padding

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyEvaluation.boolean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyEvaluation.boolean

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyEvaluation.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyEvaluation.same

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyCommitments.congruent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyCommitments.congruent

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyCommitments.equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyCommitments.equal

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyCommitments.groups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyCommitments.groups

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyCommitments.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyCommitments.same

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyCommitments.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyCommitments.recorded

/-- info: 'FormalProof4FHE.HasteBoots.HayateLayerTrace.single' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLayerTrace.single

/-- info: 'FormalProof4FHE.HasteBoots.HayateLayerTrace.values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLayerTrace.values

/-- info: 'FormalProof4FHE.HasteBoots.HayateLayerTrace.visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLayerTrace.visit

/-- info: 'FormalProof4FHE.HasteBoots.HayateLayerTrace.pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLayerTrace.pairs

/-- info: 'FormalProof4FHE.HasteBoots.HayateLayerTrace.levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLayerTrace.levels

/-- info: 'FormalProof4FHE.HasteBoots.HayateLayerTrace.perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateLayerTrace.perm

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyLevels.many_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyLevels.many_trace

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyLevels.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyLevels.ordered

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyLevels.keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyLevels.keys

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyLevels.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyLevels.length

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyLevels.setup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyLevels.setup

/-- info: 'FormalProof4FHE.HasteBoots.HayateKeyLevels.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateKeyLevels.recorded

/-- info: 'FormalProof4FHE.HasteBoots.HayateSetupReplay.mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSetupReplay.mem

/-- info: 'FormalProof4FHE.HasteBoots.HayateSetupReplay.counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSetupReplay.counted

/-- info: 'FormalProof4FHE.HasteBoots.HayateSetupReplay.profiles' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSetupReplay.profiles

/-- info: 'FormalProof4FHE.HasteBoots.HayateSetupReplay.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSetupReplay.budget

/-- info: 'FormalProof4FHE.HasteBoots.HayateSetupReplay.subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSetupReplay.subset

/-- info: 'FormalProof4FHE.HasteBoots.HayateSetupReplay.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSetupReplay.fits

/-- info: 'FormalProof4FHE.HasteBoots.HayateSetupReplay.coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSetupReplay.coverage

/-- info: 'FormalProof4FHE.HasteBoots.HayateSetupReplay.loaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSetupReplay.loaded

/-- info: 'FormalProof4FHE.HasteBoots.HayateSetupReplay.equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSetupReplay.equivalent

/-- info: 'FormalProof4FHE.HasteBoots.HayateStoredKey.forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStoredKey.forward

/-- info: 'FormalProof4FHE.HasteBoots.HayateStoredKey.backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStoredKey.backward

/-- info: 'FormalProof4FHE.HasteBoots.HayateStoredKey.store_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStoredKey.store_decode

/-- info: 'FormalProof4FHE.HasteBoots.HayateStoredKey.decode_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStoredKey.decode_store

/-- info: 'FormalProof4FHE.HasteBoots.HayateStoredKey.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStoredKey.unique

/-- info: 'FormalProof4FHE.HasteBoots.HayateStoredKey.same_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStoredKey.same_key

/-- info: 'FormalProof4FHE.HasteBoots.HayateStoredRows.locate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStoredRows.locate

/-- info: 'FormalProof4FHE.HasteBoots.HayateStoredRows.padded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStoredRows.padded

/-- info: 'FormalProof4FHE.HasteBoots.HayateStoredRows.blind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStoredRows.blind

/-- info: 'FormalProof4FHE.HasteBoots.HayateStoredRows.index' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStoredRows.index

/-- info: 'FormalProof4FHE.HasteBoots.HayateStoredRows.key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStoredRows.key

/-- info: 'FormalProof4FHE.HasteBoots.HayateStoredSetup.bindings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStoredSetup.bindings

/-- info: 'FormalProof4FHE.HasteBoots.HayateStoredSetup.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStoredSetup.result

/-- info: 'FormalProof4FHE.HasteBoots.HayateStoredSetup.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStoredSetup.trace

/-- info: 'FormalProof4FHE.HasteBoots.HayateStoredSetup.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStoredSetup.count

/-- info: 'FormalProof4FHE.HasteBoots.HayateStoredSetup.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStoredSetup.replay

/-- info: 'FormalProof4FHE.HasteBoots.HayateStoredPins.confirmed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateStoredPins.confirmed

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningGrowth.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningGrowth.step

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningGrowth.stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningGrowth.stage

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningGrowth.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningGrowth.initial

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningGrowth.rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningGrowth.rotation

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningGrowth.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningGrowth.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningGrowth.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningGrowth.main

/-- info: 'FormalProof4FHE.HasteBoots.HayateOpeningGrowth.key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOpeningGrowth.key

/-- info: 'FormalProof4FHE.HasteBoots.HayateReceiptGrowth.receipt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReceiptGrowth.receipt

/-- info: 'FormalProof4FHE.HasteBoots.HayateReceiptGrowth.guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReceiptGrowth.guard

/-- info: 'FormalProof4FHE.HasteBoots.HayateReceiptGrowth.rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReceiptGrowth.rotation

/-- info: 'FormalProof4FHE.HasteBoots.HayateReceiptGrowth.switching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateReceiptGrowth.switching

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofBook.identifiers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofBook.identifiers

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofBook.draws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofBook.draws

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofBook.hashes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofBook.hashes

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofBook.silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofBook.silent

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofBook.challenge_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofBook.challenge_table

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofBook.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofBook.keep

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofBook.setup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofBook.setup

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofBook.suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofBook.suffix

/-- info: 'FormalProof4FHE.HasteBoots.HayateOnlineGrowth.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOnlineGrowth.restrict

/-- info: 'FormalProof4FHE.HasteBoots.HayateOnlineGrowth.role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateOnlineGrowth.role

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofGuard.restore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofGuard.restore

/-- info: 'FormalProof4FHE.HasteBoots.HayateSuffixCapture.state' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSuffixCapture.state

/-- info: 'FormalProof4FHE.HasteBoots.HayateSuffixCapture.empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSuffixCapture.empty

/-- info: 'FormalProof4FHE.HasteBoots.HayateSuffixCapture.split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSuffixCapture.split

/-- info: 'FormalProof4FHE.HasteBoots.HayateSuffixCapture.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSuffixCapture.keep

/-- info: 'FormalProof4FHE.HasteBoots.HayateSuffixCapture.erase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSuffixCapture.erase

/-- info: 'FormalProof4FHE.HasteBoots.HayateSuffixCapture.mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSuffixCapture.mass

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofOnly.missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofOnly.missing

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofOnly.exceptions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofOnly.exceptions

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofOnly.restore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofOnly.restore

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofOnly.includeExceptions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofOnly.includeExceptions

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofOnly.inspected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofOnly.inspected

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofOnly.guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofOnly.guarded

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofOnly.integrity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofOnly.integrity

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofOnly.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofOnly.transfer

/-- info: 'FormalProof4FHE.HasteBoots.HayateSuffixEvents.quiet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSuffixEvents.quiet

/-- info: 'FormalProof4FHE.HasteBoots.HayateSuffixEvents.online' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSuffixEvents.online

/-- info: 'FormalProof4FHE.HasteBoots.HayateSuffixEvents.finite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSuffixEvents.finite

/-- info: 'FormalProof4FHE.HasteBoots.HayateSuffixEvents.reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSuffixEvents.reads

/-- info: 'FormalProof4FHE.HasteBoots.HayateSuffixEvents.equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSuffixEvents.equal

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofRecord.measured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofRecord.measured

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofRecord.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofRecord.covered

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofRecord.stricter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofRecord.stricter

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofRecord.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofRecord.bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofWires.stricter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofWires.stricter

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofWires.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofWires.bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofWires.fromRecord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofWires.fromRecord

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofSecurity.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofSecurity.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofSecurity.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofSecurity.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofSecurity.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofSecurity.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofSecurity.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofSecurity.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofProgram.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofProgram.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofProgram.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofProgram.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofProgram.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofProgram.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateProofProgram.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProofProgram.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateSkipLocal.seek' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSkipLocal.seek

/-- info: 'FormalProof4FHE.HasteBoots.HayateSkipLocal.length_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSkipLocal.length_le

/-- info: 'FormalProof4FHE.HasteBoots.HayateSkipLocal.more' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateSkipLocal.more

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryRun.step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryRun.step

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryRun.done' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryRun.done

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryRun.aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryRun.aligned

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryRun.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryRun.complete

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryRun.finished' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryRun.finished

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryLog.succ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryLog.succ

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryLog.bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryLog.bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryLog.tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryLog.tracked

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryLog.captured' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryLog.captured

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryLog.digest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryLog.digest

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryLog.equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryLog.equal

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryLog.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryLog.agree

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryEvents.done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryEvents.done

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryEvents.yes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryEvents.yes

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryEvents.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryEvents.finite

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryEvents.event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryEvents.event

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryEvents.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryEvents.transfer

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryRefinement.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryRefinement.valid

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryRefinement.acceptedAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryRefinement.acceptedAt

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryRefinement.lifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryRefinement.lifted

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryPq128.tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryPq128.tracked

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryPq128.captured' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryPq128.captured

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryPq128.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryPq128.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryPq128.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryPq128.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryPq128.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryPq128.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateQueryPq128.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateQueryPq128.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateCallSecurity.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCallSecurity.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateCallSecurity.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCallSecurity.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateCallSecurity.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCallSecurity.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateCallSecurity.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCallSecurity.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateCallBudget.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCallBudget.total

/-- info: 'FormalProof4FHE.HasteBoots.HayateCallBudget.accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCallBudget.accepts

/-- info: 'FormalProof4FHE.HasteBoots.HayateCallBudget.iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCallBudget.iff

/-- info: 'FormalProof4FHE.HasteBoots.HayateCallBudget.ofSteps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateCallBudget.ofSteps

/-- info: 'FormalProof4FHE.HasteBoots.HayateMeter.cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMeter.cost

/-- info: 'FormalProof4FHE.HasteBoots.HayateMeter.request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMeter.request

/-- info: 'FormalProof4FHE.HasteBoots.HayateMeter.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMeter.advance

/-- info: 'FormalProof4FHE.HasteBoots.HayateMeterRun.state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMeterRun.state

/-- info: 'FormalProof4FHE.HasteBoots.HayateMeterRun.request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMeterRun.request

/-- info: 'FormalProof4FHE.HasteBoots.HayateMeterRun.log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMeterRun.log

/-- info: 'FormalProof4FHE.HasteBoots.HayateMeterRun.accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMeterRun.accepts

/-- info: 'FormalProof4FHE.HasteBoots.HayateMetered.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMetered.same

/-- info: 'FormalProof4FHE.HasteBoots.HayateMetered.accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMetered.accepts

/-- info: 'FormalProof4FHE.HasteBoots.HayateMetered.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMetered.within

/-- info: 'FormalProof4FHE.HasteBoots.HayateMeterBook.suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMeterBook.suffix

/-- info: 'FormalProof4FHE.HasteBoots.HayateMeterBook.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateMeterBook.same

/-- info: 'FormalProof4FHE.HasteBoots.HayateBudgetEvents.atState' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBudgetEvents.atState

/-- info: 'FormalProof4FHE.HasteBoots.HayateBudgetEvents.event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBudgetEvents.event

/-- info: 'FormalProof4FHE.HasteBoots.HayateBudgetEvents.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBudgetEvents.transfer

/-- info: 'FormalProof4FHE.HasteBoots.HayateBudgetSecurity.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBudgetSecurity.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateBudgetSecurity.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBudgetSecurity.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateBudgetSecurity.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBudgetSecurity.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateBudgetSecurity.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBudgetSecurity.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateBudgetProgram.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBudgetProgram.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateBudgetProgram.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBudgetProgram.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateBudgetProgram.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBudgetProgram.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateBudgetProgram.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBudgetProgram.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateBudgetSetup.observed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBudgetSetup.observed

/-- info: 'FormalProof4FHE.HasteBoots.HayateBudgetSetup.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBudgetSetup.charge

/-- info: 'FormalProof4FHE.HasteBoots.HayateBudgetSetup.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateBudgetSetup.checked

/-- info: 'FormalProof4FHE.HasteBoots.HayateRetryPositions.slot' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRetryPositions.slot

/-- info: 'FormalProof4FHE.HasteBoots.HayateRetryPositions.valid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRetryPositions.valid

/-- info: 'FormalProof4FHE.HasteBoots.HayateRetryPositions.exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRetryPositions.exact

/-- info: 'FormalProof4FHE.HasteBoots.HayateRetryPositions.strictly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRetryPositions.strictly

/-- info: 'FormalProof4FHE.HasteBoots.HayateRetryPositions.unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRetryPositions.unique

/-- info: 'FormalProof4FHE.HasteBoots.HayateRetrySplit.right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRetrySplit.right

/-- info: 'FormalProof4FHE.HasteBoots.HayateRetrySplit.bound' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRetrySplit.bound

/-- info: 'FormalProof4FHE.HasteBoots.HayateRetrySplit.late' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRetrySplit.late

/-- info: 'FormalProof4FHE.HasteBoots.HayateRetrySplit.joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRetrySplit.joined

/-- info: 'FormalProof4FHE.HasteBoots.HayateRetrySplit.apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRetrySplit.apart

/-- info: 'FormalProof4FHE.HasteBoots.HayateRetrySplit.counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRetrySplit.counted

/-- info: 'FormalProof4FHE.HasteBoots.HayateRetrySplit.append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRetrySplit.append

/-- info: 'FormalProof4FHE.HasteBoots.HayateRetrySplit.shifted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRetrySplit.shifted

/-- info: 'FormalProof4FHE.HasteBoots.HayateRetrySplit.extra' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRetrySplit.extra

/-- info: 'FormalProof4FHE.HasteBoots.HayateRetrySplit.report' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRetrySplit.report

/-- info: 'FormalProof4FHE.HasteBoots.HayateRetryBoundary.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRetryBoundary.correct

/-- info: 'FormalProof4FHE.HasteBoots.HayateRetryBoundary.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRetryBoundary.unique

/-- info: 'FormalProof4FHE.HasteBoots.HayateRetryBoundary.chronological' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRetryBoundary.chronological

/-- info: 'FormalProof4FHE.HasteBoots.HayateRetryBoundary.plan' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRetryBoundary.plan

/-- info: 'FormalProof4FHE.HasteBoots.HayateRetryBoundary.switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRetryBoundary.switch

/-- info: 'FormalProof4FHE.HasteBoots.HayateRetryBoundary.empty' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateRetryBoundary.empty

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileRecognition.valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileRecognition.valid

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileRecognition.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileRecognition.decoded

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileRecognition.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileRecognition.unique

/-- info: 'FormalProof4FHE.HasteBoots.HayateProfileRecognition.recognized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateProfileRecognition.recognized

/-- info: 'FormalProof4FHE.HasteBoots.HayateFixtureOrder.offsets' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFixtureOrder.offsets

/-- info: 'FormalProof4FHE.HasteBoots.HayateFixtureOrder.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFixtureOrder.correct

/-- info: 'FormalProof4FHE.HasteBoots.HayateFixtureOrder.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFixtureOrder.unique

/-- info: 'FormalProof4FHE.HasteBoots.HayateFixtureData.late' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFixtureData.late

/-- info: 'FormalProof4FHE.HasteBoots.HayateFixtureData.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFixtureData.agreement

/-- info: 'FormalProof4FHE.HasteBoots.HayateFixtureReader.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFixtureReader.exact

/-- info: 'FormalProof4FHE.HasteBoots.HayateFixtureReader.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFixtureReader.unique

/-- info: 'FormalProof4FHE.HasteBoots.HayateFixtureWire.bytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFixtureWire.bytes

/-- info: 'FormalProof4FHE.HasteBoots.HayateFixtureWire.shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFixtureWire.shape

/-- info: 'FormalProof4FHE.HasteBoots.HayateFixture.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFixture.exact

/-- info: 'FormalProof4FHE.HasteBoots.HayateFixture.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFixture.unique

/-- info: 'FormalProof4FHE.HasteBoots.HayateFixture.statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFixture.statement

/-- info: 'FormalProof4FHE.HasteBoots.HayateFixture.repeated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFixture.repeated

/-- info: 'FormalProof4FHE.HasteBoots.HayateFixture.recovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFixture.recovered

/-- info: 'FormalProof4FHE.HasteBoots.HayateFixture.sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateFixture.sizes



section RetryRegression

open FormalProof4FHE.HasteBoots

private def rotationPlan : List HayateDrawPlan.Entry :=
  [.seed, .draw HayateRetryPositions.reciprocal, .identity]

private def switchingPlan : List HayateDrawPlan.Entry :=
  [.draw HayateRetryPositions.reciprocal, .finish]

-- Count two rejections at the same draw in each role. Only the first
-- two rejections change the switching-frame position.
example : HayateRetryBoundary.read rotationPlan switchingPlan [2, 3, 6, 7] = some 5 := by
  decide +kernel

example : HayateRetryBoundary.read rotationPlan switchingPlan [4] = some 3 := by
  decide +kernel

-- A seed and an identity declaration cannot carry reciprocal retries.
example : HayateRetryBoundary.read rotationPlan switchingPlan [1] = none := by
  decide +kernel

example : HayateRetryBoundary.read rotationPlan switchingPlan [2, 4] = none := by
  decide +kernel

end RetryRegression

/-- info: 'FormalProof4FHE.HasteBoots.HayateConcrete.monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConcrete.monotone

/-- info: 'FormalProof4FHE.HasteBoots.HayateConcrete.pq128Limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConcrete.pq128Limit

/-- info: 'FormalProof4FHE.HasteBoots.HayateConcrete.clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConcrete.clock

/-- info: 'FormalProof4FHE.HasteBoots.HayateConcrete.callsBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConcrete.callsBound

/-- info: 'FormalProof4FHE.HasteBoots.HayateConcrete.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConcrete.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateConcrete.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConcrete.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateConcrete.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConcrete.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateConcrete.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConcrete.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateConcrete.sameFailure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConcrete.sameFailure

/-- info: 'FormalProof4FHE.HasteBoots.HayateConcrete.sampleBudgets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConcrete.sampleBudgets

/-- info: 'FormalProof4FHE.HasteBoots.HayateConcretePublicResult.prove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConcretePublicResult.prove

/-- info: 'FormalProof4FHE.HasteBoots.HayateConcretePublicSecurity.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConcretePublicSecurity.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateConcretePublicSecurity.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConcretePublicSecurity.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateConcretePublicSecurity.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConcretePublicSecurity.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateConcretePublicSecurity.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConcretePublicSecurity.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateResourceComparison.excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateResourceComparison.excludes

/-- info: 'FormalProof4FHE.HasteBoots.HayateResourceComparison.count' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateResourceComparison.count

/-- info: 'FormalProof4FHE.HasteBoots.HayateResourceComparison.excludesWithLimits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateResourceComparison.excludesWithLimits

/-- info: 'FormalProof4FHE.HasteBoots.HayateResourceComparison.attempts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateResourceComparison.attempts

/-- info: 'FormalProof4FHE.HasteBoots.HayateConcreteProgram.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConcreteProgram.transfer

/-- info: 'FormalProof4FHE.HasteBoots.HayateConcreteProgram.protocol16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConcreteProgram.protocol16

/-- info: 'FormalProof4FHE.HasteBoots.HayateConcreteProgram.protocol17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConcreteProgram.protocol17

/-- info: 'FormalProof4FHE.HasteBoots.HayateConcreteProgram.one16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConcreteProgram.one16

/-- info: 'FormalProof4FHE.HasteBoots.HayateConcreteProgram.one17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateConcreteProgram.one17

/-- info: 'FormalProof4FHE.HasteBoots.HayateExecutionJournal.check_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExecutionJournal.check_exact

/-- info: 'FormalProof4FHE.HasteBoots.HayateExecutionJournal.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExecutionJournal.exact

/-- info: 'FormalProof4FHE.HasteBoots.HayateExecutionJournal.schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExecutionJournal.schedule

/-- info: 'FormalProof4FHE.HasteBoots.HayateExecutionJournal.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateExecutionJournal.budget

/-- info: 'FormalProof4FHE.HasteBoots.HayateWiredJournal.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWiredJournal.exact

/-- info: 'FormalProof4FHE.HasteBoots.HayateWiredJournal.read_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWiredJournal.read_exact

/-- info: 'FormalProof4FHE.HasteBoots.HayateWiredJournal.resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.HayateWiredJournal.resolves
